(* SIMP_PLAN WP4 class (c), SAddClause: ms_solver_add_clause on the base solver
   under the simp-phase invariant swf H R X Z (theories/Simp_State.thy), and
   (later sections) the simp-mode ms_simp_add_clause.

   The core proof (core/Input2.thy, ms_solver_add_clause'_spec) uses
   solver_wf only in
     - the unit case (enqueue: W0/W1/arena_wf; propagate: solver_wf);
     - the long case (arena_wf for the allocation, inp_push_attach_pre and
       ms_solver_attach_clause'_wf);
     - norm_facts (W0/W1 only).
   These lemmas are copied below (suffix _s) with
     - ms_solver_propagate'_swf (SPropagate) in place of the core propagate
       spec; its result spg_post replaces pg_post/PO/CM, so the unit case is
       recorded as unit_res_s;
     - inp_alloc_ok' / arena_wf' (allocation into an arena with slack and the
       extra clause field), inp_push_attach_spre and
       ms_solver_attach_clause'_swf (SBCP) in the long case.
   The step relation is sinp_add (inp_add of Input_Steps with these two
   changes); sinp_add_swf shows that it preserves swf H R X Z. *)
theory SAddClause
  imports SPropagate "MiniSat_AC2.Input2"
begin

section ‹Propagation with the typing of the conflict cell›

lemma SPO_ok: "SPO H R X Z c ⟹ ok c"
  by (simp add: SPO_def POv_def)

text ‹Copy of ‹ms_solver_propagate'_spec_ty› (Maintain2.thy:117) under ‹swf›
  (the proof of ‹ms_solver_propagate'_swf› with the typing of the cell).›
lemma ms_solver_propagate'_swf_ty:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs"
    and loc: "sloc s p (ptr_span cf)" and vc: "IS_VALID(32 word) s cf"
  shows "ms_solver_propagate' p cf ∙ s ⦃λr t. sstep s p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s x) ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ spg_post H R X Z cs cs' (heap_w32 t cf))) ∨ (r = Result 0 ∧ Dead t p))⦄"
proof -
  let ?c0 = "clean_all_eff cs"
  note EN = SPO_entry[OF wf okc]
  have aw: "arena_wf' (ar cs)" by (rule swf_arena[OF wf])
  have nf: "¬ failed cs" using swfD(1)[OF wf] by (simp add: W0_def)
  show ?thesis
    unfolding pg_fold
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_spec_w2[OF rep aw]])
    subgoal premises H for r t0
    proof -
      have r1: "r = Result 1" and rt0: "solver_rep t0 p ?c0" and st0: "sstep s p {} t0" using H nf EN(3) by simp_all
      note OUT = pg_outer_spec_s[OF rt0 refl EN(1) EN(2)]
      show ?thesis
        unfolding r1
        apply simp
        apply runs_to_vcg
        subgoal by (rule solver_rep_valid[OF rt0])
        apply (rule runs_to_weaken[OF OUT])
        apply (rule conjI)
         prefer 2
        subgoal for r t
          using sstep_trans[OF st0, of "{}" t] sstep_mono[of s p "{}" t "ptr_span cf"]
            BCP3.sstep_typing_out[of s p "{}" t "ptr_span cf"] loc by auto
        apply (intro allI impI)
        subgoal premises Q for r t v
        proof -
          obtain cfl np where v: "v = (cfl, np)" by (cases v)
          have st: "sstep s p {} t" by (rule sstep_trans[OF st0]) (use Q in simp)
          have tyt: "∀x∈ptr_span cf. heap_typing t x = heap_typing s x"
            by (rule BCP3.sstep_typing_out[OF st loc]) simp
          obtain c where rt: "solver_rep t p c" and prc: "sprel2 R cs c"
            and md: "(cfl = 0xFFFFFFFF ∧ SPO H R X Z c ∧ qh c = length (trail c)) ∨ (∃qc. SCM H R X Z c cfl qc)"
            using Q v by blast
          note CF2 = pg_cf_step[OF st loc vc]
          have pp: "pfin_ok np c ⟹ spg_post H R X Z cs (pctr np c) cfl"
            unfolding spg_post_def by (intro exI[of _ c] exI[of _ np]) (use prc md in ‹simp add: cref_undef_def›)
          show ?thesis
            unfolding v prod.case
            apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF pg_fin_typ
                      pg_fin_spec[OF rt CF2[THEN conjunct2] CF2[THEN conjunct1]]]])
            subgoal for r' t'
              using sstep_trans[OF st, of "ptr_span cf" t'] pp tyt by (cases "pfin_ok np c") auto
            done
        qed
        done
    qed
    done
qed

section ‹Allocation of an original clause into an ‹arena_wf'› arena›

text ‹Copies of ‹slot_at›, ‹new_ref_fresh'› and ‹inp_alloc_aalloc›
  (Input.thy:1060-1119) with ‹arena_wf'›.›
lemma slot_at_w2:
  assumes "arena_wf' B" "s ∈ set (a_slots B)"
  shows "a_slots B ! aidx B (s_ref s) = s"
proof -
  obtain j where j: "j < length (a_slots B)" "s = a_slots B ! j" using assms(2) by (auto simp: in_set_conv_nth)
  have r: "s_ref s ∈ arefs B" using assms(2) by (simp add: arefs_def)
  note A = aidx_props_w2[OF assms(1) r]
  have "aidx B (s_ref s) = j"
    using distinct_map_nth_inj[OF arena_refs_distinct_w2[OF assms(1)] A(1) j(1)] A(2) j(2) by simp
  then show ?thesis using j(2) by simp
qed

lemma new_ref_fresh_w2:
  assumes wf: "arena_wf' T"
  shows "(of_nat (a_words T) :: 32 word) ∉ arefs T"
proof
  assume "(of_nat (a_words T) :: 32 word) ∈ arefs T"
  then obtain j where j: "j < length (a_slots T)" "s_ref (a_slots T ! j) = of_nat (a_words T)"
    by (auto simp: arefs_def in_set_conv_nth)
  have W: "unat (s_ref (a_slots T ! j)) = sum_list (map s_aw (take j (a_slots T)))"
    "csize (s_cl (a_slots T ! j)) ≤ s_aw (a_slots T ! j)" "a_words T = sum_list (map s_aw (a_slots T))"
    "a_words T ≤ 2^32 - 1"
    using wf j(1) by (simp_all add: arena_wf'_def)
  have "sum_list (map s_aw (a_slots T)) = sum_list (map s_aw (take j (a_slots T))) + s_aw (a_slots T ! j) +
          sum_list (map s_aw (drop (Suc j) (a_slots T)))"
    using j(1) by (metis add.assoc id_take_nth_drop map_append sum_list_append list.map(2) sum_list.Cons)
  moreover have "0 < s_aw (a_slots T ! j)" using W(2) by (simp add: csize_def)
  ultimately have lt: "unat (s_ref (a_slots T ! j)) < a_words T" using W by linarith
  have "unat (of_nat (a_words T) :: 32 word) = a_words T" using W(4) by (simp add: unat_of_nat_eq)
  then show False using lt j(2) by simp
qed

lemma inp_alloc_aalloc_w2:
  assumes wf: "arena_wf' A" and ok: "Arena.alloc_ok A Ks False"
  shows "inp_alloc_ok' A (aalloc A Ks False) (of_nat (a_words A)) Ks"
proof -
  let ?A = "aalloc A Ks False" and ?S = "new_slot A Ks False" and ?r = "of_nat (a_words A) :: 32 word"
  have W: "arena_wf' ?A" by (rule arena_wf'_alloc[OF wf ok])
  have sl: "a_slots ?A = a_slots A @ [?S]" by (simp add: aalloc_def)
  have Sin: "?S ∈ set (a_slots ?A)" using sl by simp
  have Sr: "s_ref ?S = ?r" by (simp add: new_slot_def)
  have Sat: "a_slots ?A ! aidx ?A ?r = ?S" using slot_at_w2[OF W Sin] Sr by simp
  have cS: "aclause ?A ?r = new_clause Ks (alloc_x A False) False" using Sat by (simp add: aclause_def new_slot_def)
  have ar: "arefs ?A = insert ?r (arefs A)" using sl Sr by (auto simp: arefs_def)
  have old: "aclause ?A r' = aclause A r' ∧ alive ?A r' = alive A r'" if r': "r' ∈ arefs A" for r'
  proof -
    obtain t where t: "t ∈ set (a_slots A)" "r' = s_ref t" using r' by (auto simp: arefs_def)
    have tA: "t ∈ set (a_slots ?A)" using t(1) sl by simp
    have e1: "a_slots ?A ! aidx ?A r' = t" using slot_at_w2[OF W tA] t(2) by simp
    have e2: "a_slots A ! aidx A r' = t" using slot_at_w2[OF wf t(1)] t(2) by simp
    have "r' ∈ arefs ?A" using ar r' by simp
    then show ?thesis using e1 e2 r' by (simp add: aclause_def alive_def)
  qed
  show ?thesis
    unfolding inp_alloc_ok'_def
    using W new_ref_fresh_w2[OF wf] ar old cS Sat sl
    by (auto simp: aalloc_def alive_def new_clause_def new_slot_def)
qed

section ‹The step relation and ‹swf› preservation›

text ‹Facts of the kept list (‹norm_facts›, Input2.thy:1100) from W0 and W1.›
lemma norm_facts_s:
  assumes W0: "W0 cs" and W1: "W1 cs" and inp: "inp_in cs C Cs" and n: "inp_normC cs Cs = Some Ks"
  shows "distinct (map lit_var Ks)" "sorted_wrt (<) Ks" "set Ks ⊆ set C"
    "∀l∈set Ks. valid_lit (nv cs) l ∧ ¬ true_lit cs l ∧ ¬ false_lit cs l"
    "∀l∈set Ks. enq_pre cs l"
proof -
  have n': "inp_normT cs Cs = Some Ks" using n inp_normC_T[OF W0 W1 inp_in_Cs(2)[OF inp]] by simp
  note N = inp_normT_props(3)[OF W0 W1 inp n']
  show "distinct (map lit_var Ks)" "sorted_wrt (<) Ks" "set Ks ⊆ set C"
    "∀l∈set Ks. valid_lit (nv cs) l ∧ ¬ true_lit cs l ∧ ¬ false_lit cs l" using N by simp_all
  show "∀l∈set Ks. enq_pre cs l"
    using N assigned_lit_cases[OF W0 W1] by (auto simp: enq_pre_def)
qed

text ‹The unit case: propagation from the enqueued state ‹c1›, then
  ‹ok := (conflict == CREF_UNDEF)›.›
definition unit_res_s :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ cst ⇒ bool" where
  "unit_res_s H R X Z c1 c' ⟷
     (∃c'' cr. spg_post H R X Z c1 c'' cr ∧ c' = (if cr = cref_undef then c'' else c''⦇ok := False⦈))"

text ‹‹inp_add› (Input_Steps.thy:551) under ‹swf›: the unit case is
  ‹unit_res_s› (from a root-level state), the long case allocates with
  ‹inp_alloc_ok'›.›
inductive sinp_add :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ lit list ⇒ cst ⇒ bool"
  for H R X Z where
  not_ok: "¬ ok cs ⟹ sinp_add H R X Z cs C cs"
| sat: "ok cs ⟹ inp_in cs C Cs ⟹ inp_normC cs Cs = None ⟹ sinp_add H R X Z cs C cs"
| empty: "ok cs ⟹ inp_in cs C Cs ⟹ inp_normC cs Cs = Some [] ⟹ sinp_add H R X Z cs C (cs⦇ok := False⦈)"
| unit: "ok cs ⟹ tlim cs = [] ⟹ inp_in cs C Cs ⟹ inp_normC cs Cs = Some [l] ⟹
         unit_res_s H R X Z (enq cs l cref_undef) c' ⟹ sinp_add H R X Z cs C c'"
| long: "ok cs ⟹ inp_in cs C Cs ⟹ inp_normC cs Cs = Some Ks ⟹ 2 ≤ length Ks ⟹
         inp_alloc_ok' (ar cs) A' r Ks ⟹ sinp_add H R X Z cs C (attach_eff (inp_push cs A' r) r)"

text ‹Copy of ‹inp_push_wl_inv› (Input_Steps.thy:497) without W5.›
lemma inp_push_wl_inv_s:
  assumes dba: "db_refs cs ⊆ arefs (ar cs)" and al: "inp_alloc_ok' (ar cs) A' r Ks" and two: "2 ≤ length Ks"
    and un: "∀l∈set Ks. lit_neg l ∉ set (trail cs)" and wi: "wl_inv Q cs"
  shows "wl_inv Q (inp_push cs A' r)"
  unfolding wl_inv_def
proof (intro ballI allI impI)
  let ?c = "inp_push cs A' r"
  fix r' k assume r': "r' ∈ db_refs ?c" and k: "k < (2::nat)"
    and f: "lit_neg (clits ?c r' ! k) ∈ set (take Q (trail ?c))"
  show "∃Ks'∈set (clits ?c r'). Ks' ∈ set (trail ?c) ∧ lv ?c (lit_var Ks') ≤ lv ?c (lit_var (clits ?c r' ! k))"
  proof (cases "r' = r")
    case True
    then have "clits ?c r' ! k ∈ set Ks" using al k two by (simp add: inp_alloc_ok'_def clits_def cl_def)
    then show ?thesis using f un by (auto dest: in_set_takeD)
  next
    case False
    then have r1: "r' ∈ db_refs cs" using r' by simp
    then have e: "clits ?c r' = clits cs r'" using al dba by (auto simp: inp_alloc_ok'_def clits_def cl_def)
    show ?thesis using wi r1 k f unfolding e wl_inv_def by simp
  qed
qed

lemma swf_not_ok: "swf H R X Z cs ⟹ swf H R X Z (cs⦇ok := False⦈)"
  by (rule swf_m7_not_ok) (simp add: swf_m7_iff)

lemma unit_res_s_swf: "unit_res_s H R X Z c1 c' ⟹ swf H R X Z c'"
proof -
  assume "unit_res_s H R X Z c1 c'"
  then obtain c'' cr where pp: "spg_post H R X Z c1 c'' cr"
    and e: "c' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)" by (auto simp: unit_res_s_def)
  show ?thesis
  proof (cases "cr = cref_undef")
    case True then show ?thesis using spg_post_swf(1)[OF pp] e by simp
  next
    case False then show ?thesis using spg_post_swf(2)[OF pp] e SCM_not_ok_swf by auto
  qed
qed

theorem sinp_add_swf:
  assumes st: "sinp_add H R X Z cs C cs'" and wf: "swf H R X Z cs"
  shows "swf H R X Z cs'"
  using st
proof cases
  case not_ok then show ?thesis using wf by simp
next
  case (sat Cs) then show ?thesis using wf by simp
next
  case (empty Cs) then show ?thesis using swf_not_ok[OF wf] by simp
next
  case (unit Cs l) then show ?thesis using unit_res_s_swf by blast
next
  case (long Cs Ks A' r)
  note W = swfD[OF wf]
  note NF = norm_facts_s[OF W(1,2) long(3,4)]
  have Kv: "∀l∈set Ks. valid_lit (nv cs) l" and Kf: "∀l∈set Ks. lit_neg l ∉ set (trail cs)"
    using NF(4) by (simp_all add: false_lit_def)
  note sp = inp_push_attach_spre[OF wf long(6,5) NF(1) Kv]
  note AS = attach_swf[OF sp]
  have rn: "r ∉ arefs (ar cs)" using long(6) by (simp add: inp_alloc_ok'_def)
  have Ra0: "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using W(6) unfolding SW5_def by (elim conjE) assumption
  have Ra: "R ⊆ arefs (ar cs)" using Ra0 by blast
  have rR: "r ∉ R" using rn Ra by blast
  have sdc: "SD R (inp_push cs A' r) = inp_push (SD R cs) A' r"
    using rR by (simp add: Simp_State.drop_refs_def inp_push_def)
  have dba: "db_refs (SD R cs) ⊆ arefs (ar (SD R cs))"
    using SW5_db_arefs[OF W(6)] by (auto simp: db_refs_drop db_refs_def)
  have w7: "W7 (SD R (inp_push cs A' r))"
  proof -
    have "wl_inv (qh cs) (SD R cs)" using W(9) long(2) by (simp add: W7_def)
    note wi = this
    have "wl_inv (qh cs) (inp_push (SD R cs) A' r)"
      by (rule inp_push_wl_inv_s[OF dba _ long(5) _ wi]) (use long(6) Kf in auto)
    then show ?thesis unfolding sdc by (simp add: W7_def)
  qed
  show ?thesis using AS w7 long(1) by (simp add: swf_m7_iff)
qed


section ‹The unit case (copy of Input2.thy:775-892)›

definition sub_post :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ MsSolver_C ptr ⇒
    (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sub_post H R X Z c1 p r t ⟷ (r = Result () ∧ (∃c'. solver_rep t p c' ∧ unit_res_s H R X Z c1 c')) ∨
     (r = Exn 0 ∧ Dead t p)"

lemma sub_post_frame: "sub_post H R X Z c1 p r t ⟹ lframe Y t t' ⟹ Y ∩ sfp t p = {} ⟹ sub_post H R X Z c1 p r t'"
  unfolding sub_post_def using solver_rep_frame[of t p _ Y t'] Dead_frame[of t p Y t'] by blast

lemma ac_ubody_spec_s:
  assumes rep: "solver_rep s1 p c1" and wf: "swf H R X Z c1" and okc: "ok c1"
    and lc: "sloc s1 p (ptr_span cf)" and rc: "root_ptr_valid (heap_typing s1) cf"
  shows "ac_ubody p cf ∙ s1 ⦃λr t. sstep s1 p (ptr_span cf) t ∧ (∀x∈ptr_span cf. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ sub_post H R X Z c1 p r t⦄"
proof -
  have vc: "IS_VALID(32 word) s1 cf" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  show ?thesis
    unfolding ac_ubody_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF ms_solver_propagate'_swf_ty[OF rep wf okc lc vc]])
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
        show ?thesis using True dd st1 tc1 by (simp; runs_to_vcg; auto simp: sub_post_def Dead_def)
      next
        case False
        then obtain c' where r1: "r1 = Result 1" and R1: "solver_rep t1 p c'" and pp: "spg_post H R X Z c1 c' (heap_w32 t1 cf)"
          using P by auto
        let ?v = "if heap_w32 t1 cf = 0xFFFFFFFF then 1 else (0::8 word)"
        note OW = ok_write_gen[OF R1, of ?v]
        let ?t2 = "heap_MsSolver_C_map p (λ_. MsSolver_C.ok_C_update (λ_. ?v) (heap_MsSolver_C t1 p)) t1"
        have st2: "sstep s1 p (ptr_span cf) ?t2" by (rule sstep_trans_sloc[OF st1 _ empty_subsetI lc1]) (use OW in simp)
        have ty2: "heap_typing ?t2 = heap_typing t1" by simp
        note D = spg_postD(3)[OF pp]
        have ub: "sub_post H R X Z c1 p (Result ()) ?t2"
        proof (cases "heap_w32 t1 cf = cref_undef")
          case True
          have "SPO H R X Z c'" using D True SCM_ne_undef by blast
          then have "c'⦇ok := ?v ≠ 0⦈ = c'" using True SPO_ok[of H R X Z c'] by (simp add: cref_undef_def)
          then have "solver_rep ?t2 p c'" using OW by simp
          moreover have "unit_res_s H R X Z c1 c'"
            unfolding unit_res_s_def using pp True by (intro exI[of _ c'] exI[of _ "heap_w32 t1 cf"]) simp
          ultimately show ?thesis unfolding sub_post_def by blast
        next
          case F: False
          have "?v = 0" using F by (simp add: cref_undef_def)
          then have "solver_rep ?t2 p (c'⦇ok := False⦈)" using OW by simp
          moreover have "unit_res_s H R X Z c1 (c'⦇ok := False⦈)"
            unfolding unit_res_s_def using pp F by (intro exI[of _ c'] exI[of _ "heap_w32 t1 cf"]) simp
          ultimately show ?thesis unfolding sub_post_def by blast
        qed
        show ?thesis
          unfolding r1 apply simp
          apply runs_to_vcg
          using vc1 solver_rep_valid[OF R1] st2 ty2 tc1 ub OW by auto
      qed
    qed
    done
qed

lemma ac_unit_spec_s:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and okc: "ok cs" and pre: "enq_pre cs l"
    and d0: "tlim cs = []" and c0: "IS_VALID(32 word) s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"
      "sint (heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))) = l"
  shows "ac_unit p lp ∙ s ⦃λr t. sstep s p {} t ∧
     ((r = Result () ∧ (∃c'. solver_rep t p c' ∧ unit_res_s H R X Z (enq cs l cref_undef) c')) ∨ (r = Exn 0 ∧ Dead t p))⦄"
proof -
  note W = swfD[OF wf]
  have w0: "length (rsn cs) = nv cs" "length (lvl cs) = nv cs" using W(1) by (simp_all add: W0_def)
  have aw: "arena_wf' (ar cs)" by (rule swf_arena[OF wf])
  have ro: "reason_ok (SD R cs) l cref_undef" using d0 by (simp add: reason_ok_def dl_def)
  have nf: "¬ failed cs" and dls: "dl cs < 2^31" using W(1) by (simp_all add: W0_def ms_int_max_def)
  have lr: "- 2147483648 ≤ l" "l ≤ 2147483647"
    using c0(2) sint_ge[of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"]
      sint_lt[of "heap_w32 s (PTR_COERCE(32 signed word → 32 word) (ldata s lp))"] by simp_all
  have la: "lit_of (ms_lit_from_int' l) = l" by (rule ms_lit_from_int'_spec[OF lr])
  let ?c1 = "enq cs l cref_undef"
  have wf1: "swf H R X Z ?c1" by (rule enq_swf[OF wf pre ro])
  have ok1: "ok ?c1" using okc by simp
  have uo: "uenq_ok cs (ms_lit_from_int' l) 0xFFFFFFFF"
  proof -
    have pre': "enq_pre cs (lit_of (ms_lit_from_int' l))" using pre la by simp
    show ?thesis using nf pre' enq_value_undef[OF W(1,2) pre'] enq_trail_room[OF W(1,2) pre']
      by (auto simp: uenq_ok_def enq_pre_def valid_lit_def cref_undef_def)
  qed
  have V: "ms_solver_unchecked_enqueue' p (ms_lit_from_int' l) 0xFFFFFFFF ∙ s ⦃λr t. sstep s p {} t ∧
              r = Result 1 ∧ solver_rep t p ?c1⦄"
    by (rule runs_to_weaken[OF ms_solver_unchecked_enqueue'_spec_w2[OF rep w0 aw dls]])
       (use uo la in ‹simp add: cref_undef_def›)
  define Rq where "Rq = (λ(r :: (8 word option, unit) exception_or_result) t.
      (r = Result () ∧ (∃c'. solver_rep t p c' ∧ unit_res_s H R X Z (enq cs l cref_undef) c')) ∨ (r = Exn 0 ∧ Dead t p))"
  have Rfr: "Rq r t'" if "Rq r t" "lframe X t t'" "X ∩ sfp t p = {}" for r t t' X
    using that solver_rep_frame[of t p _ X t'] Dead_frame[of t p X t'] unfolding Rq_def by blast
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
            apply (rule runs_to_weaken[OF w32_stack_wrapV[OF r1 al, where Y="{}" and R="sub_post H R X Z ?c1 p"]])
            subgoal for s1 by (rule runs_to_weaken[OF ac_ubody_spec_s[OF _ wf1 ok1]]) auto
            subgoal for r t by (erule sub_post_frame) auto
            subgoal for r t
              using sstep_trans[OF st1, of "{}"] by (auto simp: sub_post_def unit_res_s_def)
            done
        qed
        done
    qed
    done
qed

section ‹The long case (copy of Input2.thy:918-1063)›

definition slb_post :: "cst ⇒ lit list ⇒ MsSolver_C ptr ⇒ (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "slb_post cs Ks p r t ⟷ (r = Result () ∧ (∃A' rr. inp_alloc_ok' (ar cs) A' rr Ks ∧ solver_rep t p (attach_eff (inp_push cs A' rr) rr))) ∨
     (r = Exn 0 ∧ Dead t p)"

lemma slb_post_frame: "slb_post cs Ks p r t ⟹ lframe Y t t' ⟹ Y ∩ sfp t p = {} ⟹ slb_post cs Ks p r t'"
  unfolding slb_post_def using solver_rep_frame[of t p _ Y t'] Dead_frame[of t p Y t'] by blast

lemma ac_lbody_spec_s:
  assumes rep: "solver_rep s1 p cs" and wf: "swf H R X Z cs" and ir: "irep s1 lp Ks"
    and Ks: "2 ≤ length Ks" "distinct (map lit_var Ks)" "∀l∈set Ks. valid_lit (nv cs) l"
    and lc: "sloc s1 p (ptr_span rp)" and rc: "root_ptr_valid (heap_typing s1) rp"
  shows "ac_lbody p lp rp ∙ s1 ⦃λr t. sstep s1 p (ptr_span rp) t ∧ (∀x∈ptr_span rp. heap_typing t x = heap_typing s1 x) ∧
           (∃c. solver_rep t p c) ∧ slb_post cs Ks p r t⦄"
proof -
  have vr: "IS_VALID(32 word) s1 rp" by (rule core.root_ptr_valid_ptr_valid[OF rc])
  have dr: "ptr_span rp ∩ sfp s1 p = {}" using lc by (auto simp: sloc_def)
  have rl: "int.rep s1 lp (map word_of_int Ks)" using ir by (simp add: irep_def)
  have ms: "map sint (map word_of_int Ks :: 32 word list) = Ks"
    using ir irange_map_sint[of Ks] by (simp only: irep_def)
  have aw: "arena_wf' (ar cs)" by (rule swf_arena[OF wf])
  let ?A' = "aalloc (ar cs) Ks False" and ?rr = "of_nat (a_words (ar cs)) :: 32 word"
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
          by (rule BCP3.sstep_typing_out[OF fail(3) lc]) simp
        have lc1: "sloc t1 p (ptr_span rp)" by (rule pg_sloc_step[OF st ty lc])
        show ?thesis
          unfolding fail(1)
          apply simp
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF solver_fail'_solver[OF fail(2), of "{}"]])
          subgoal for r u
            using sstep_trans_sloc[OF st _ empty_subsetI lc1, of u] BCP3.sstep_typing_out[of t1 p "{}" u "ptr_span rp"] lc1 ty
            by (auto simp: slb_post_def Dead_def)
          done
      next
        case ok
        have al: "inp_alloc_ok' (ar cs) ?A' ?rr Ks" by (rule inp_alloc_aalloc_w2[OF aw ok(2)])
        have pre: "attach_spre H R X Z (inp_push cs ?A' ?rr) ?rr" by (rule inp_push_attach_spre[OF wf al Ks])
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
                  using sstep_trans_sloc[OF ok(6) _ empty_subsetI lc1, of u] BCP3.sstep_typing_out[of t1 p "{}" u "ptr_span rp"] lc1 ok(5)
                  by (auto simp: slb_post_def Dead_def)
                done
            next
              case pok
              have st2: "sstep s1 p (ptr_span rp) t2" by (rule sstep_trans_sloc[OF ok(6) pok(3) empty_subsetI lc1])
              have ty2: "∀x∈ptr_span rp. heap_typing t2 x = heap_typing s1 x"
                using BCP3.sstep_typing_out[OF pok(3) lc1] ok(5) by simp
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
                apply (rule runs_to_weaken[OF ms_solver_attach_clause'_swf[OF pok(2) pre]])
                subgoal for r3 t3
                  using sstep_trans_sloc[OF st2 _ empty_subsetI lc2, of t3] BCP3.sstep_typing_out[of t2 p "{}" t3 "ptr_span rp"] lc2 ty2 al
                  by (auto simp: slb_post_def Dead_def; runs_to_vcg; auto)
                done
            qed
          qed
          done
      qed
    qed
    done
qed

lemma ac_long_spec_s:
  assumes rep: "solver_rep s p cs" and wf: "swf H R X Z cs" and ir: "irep s lp Ks"
    and Ks: "2 ≤ length Ks" "distinct (map lit_var Ks)" "∀l∈set Ks. valid_lit (nv cs) l"
    and ls: "lsep s p lp"
  shows "ac_long p lp ∙ s ⦃λr t. sstep s p {} t ∧ slb_post cs Ks p r t⦄"
  unfolding ac_long_fold
  apply runs_to_vcg
  subgoal premises B for d ptr vs
  proof -
    have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(32 word) (heap_typing s)" using B by simp
    note sfa = stack_alloc_facts[OF al]
    have dl: "ptr_span ptr ∩ int.fp s lp = {}" using sfa(2) ls by (auto simp: lsep_def)
    show ?thesis
      unfolding One_nat_def[symmetric]
      apply (rule runs_to_weaken[OF w32_stack_wrapV[OF rep al, where Y="{}" and R="slb_post cs Ks p"]])
      subgoal premises C for s1
      proof -
        have f1: "lframe (ptr_span ptr) s s1" using C by simp
        have ir1: "irep s1 lp Ks" using irep_frame[OF ir f1] dl by (simp add: Int_commute)
        show ?thesis by (rule runs_to_weaken[OF ac_lbody_spec_s[OF _ wf ir1 Ks]]) (use C in auto)
      qed
      subgoal for r t by (erule slb_post_frame) auto
      subgoal for r t by simp
      done
  qed
  done

section ‹The cases and the whole function (copy of Input2.thy:1122-1415)›

definition scase_post :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ cst ⇒ int list ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ lifted_globals ⇒
    (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "scase_post H R X Z cs C p lp u r t ⟷ astep u p lp {} t ∧
     ((r = Result () ∧ (∃cs' W'. jrep t p lp cs' W' ∧ sinp_add H R X Z cs C cs')) ∨ (r = Exn 0 ∧ Dead t p))"

lemma ac_case_spec_s:
  assumes jr: "jrep u p lp cs Ks" and wf: "swf H R X Z cs" and okc: "ok cs" and d0: "tlim cs = []"
    and inp: "inp_in cs C Cs" and nK: "inp_normC cs Cs = Some Ks" and jk: "unat j = length Ks"
  shows "ac_cases p lp j ∙ u ⦃scase_post H R X Z cs C p lp u⦄"
proof -
  have rep: "solver_rep u p cs" and ir: "irep u lp Ks" and ls: "lsep u p lp" using jr by (simp_all add: jrep_def)
  note NF = norm_facts_s[OF swfD(1,2)[OF wf] inp nK]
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
      using True OW lift[of _ "cs⦇ok := False⦈"] sinp_add.empty[where H=H and R=R and X=X and Z=Z, OF okc inp] nK K0
      by (auto simp: scase_post_def)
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
        apply (rule runs_to_weaken[OF ac_unit_spec_s[OF rep wf okc pre d0 c0]])
        subgoal for r t
        proof (elim conjE disjE exE)
          fix c' assume st: "sstep u p {} t" and r: "r = Result ()" and rt: "solver_rep t p c'" and ur: "unit_res_s H R X Z (enq cs l cref_undef) c'"
          have ia: "sinp_add H R X Z cs C c'" by (rule sinp_add.unit[OF okc d0 inp nK[unfolded K1] ur])
          show ?thesis using lift[OF st rt] r ia by (auto simp: scase_post_def)
        next
          assume st: "sstep u p {} t" and r: "r = Exn 0" and dd: "Dead t p"
          show ?thesis using liftD[OF st] r dd by (simp add: scase_post_def)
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
        apply (rule runs_to_weaken[OF ac_long_spec_s[OF rep wf ir K2 NF(1) Kv ls]])
        subgoal premises P for r t
        proof -
          have st: "sstep u p {} t" and lb: "slb_post cs Ks p r t" using P by simp_all
          show ?thesis using lb unfolding slb_post_def
          proof (elim disjE conjE exE)
            fix A' rr assume r: "r = Result ()" and al: "inp_alloc_ok' (ar cs) A' rr Ks"
              and rt: "solver_rep t p (attach_eff (inp_push cs A' rr) rr)"
            show ?thesis using lift[OF st rt] r sinp_add.long[OF okc inp nK K2 al]
              by (auto simp: scase_post_def)
          next
            assume "r = Exn 0" "Dead t p" then show ?thesis using liftD[OF st] by (simp add: scase_post_def)
          qed
        qed
        done
    qed
  qed
qed

lemma ac_tail_spec_s:
  assumes jr: "jrep u p lp cs W" and wf: "swf H R X Z cs" and okc: "ok cs" and d0: "tlim cs = []"
    and inp: "inp_in cs C Cs" and nK: "inp_normC cs Cs = Some Ks" and jk: "unat j = length Ks"
    and kw: "length Ks ≤ length W" and tk: "take (length Ks) W = Ks"
    and xa: "xsep u p lp (ptr_span acc)" and va: "IS_VALID(8 word) u acc"
  shows "ac_tail p lp acc j ∙ u ⦃λr t. astep u p lp (ptr_span acc) t ∧
     ((r = Exn 1 ∧ (∃cs' W'. jrep t p lp cs' W' ∧ sinp_add H R X Z cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Exn 0 ∧ Dead t p))⦄"
proof -
  let ?t1 = "heap_MsIntVec_C_update (λh. h(lp := MsIntVec_C.size_C_update (λ_. j) (h lp))) u"
  note SW = jrep_size_write[OF jr, of j]
  have SW': "jrep ?t1 p lp cs Ks ∧ astep u p lp {} ?t1" using SW jk kw tk by simp
  note CS = ac_case_spec_s[OF SW'[THEN conjunct1] wf okc d0 inp nK jk]
  have st1: "astep u p lp {} ?t1" using SW' by simp
  show ?thesis
    unfolding ac_tail_fold
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF CS])
    subgoal premises P for r t2
    proof -
      have st2: "astep u p lp {} t2" using P st1 astep_trans[OF st1, of "{}" t2] by (simp add: scase_post_def)
      have xa2: "xsep t2 p lp (ptr_span acc)" using xsep_step[OF st2 xa] by blast
      have va2: "IS_VALID(8 word) t2 acc" by (rule xsep_valid[OF st2 xa subset_refl va])
      consider (ok) cs' W' where "r = Result ()" "jrep t2 p lp cs' W'" "sinp_add H R X Z cs C cs'"
        | (dead) "r = Exn 0" "Dead t2 p" using P by (auto simp: scase_post_def)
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

text ‹‹ms_solver_add_clause› on a well-formed solver and a caller vector
  ‹literals› (holding ‹C›) separated from the solver; ‹*accepted› is a caller
  cell outside both.  A normal return (1) is a step ‹sinp_add H R X Z› of
  Input_Steps (not ok / satisfied / empty / unit / unit conflict / long) and
  ‹*accepted› is the resulting ‹ok›; the vector then holds some list (the
  normalised clause, except on the early accept).  Every other outcome is a
  release-only state (‹Dead›): a failed or non-root entry, a bad literal, a
  sort failure (impossible but checked), allocation failure, or a failure
  inside enqueue/propagate/attach.›
theorem ms_solver_add_clause'_swf:
  assumes jr: "jrep s p lp cs C" and wf: "swf H R X Z cs"
    and xa: "xsep s p lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc"
  shows "ms_solver_add_clause' p lp acc ∙ s ⦃λr t. astep s p lp (ptr_span acc) t ∧
     ((r = Result 1 ∧ (∃cs' W. jrep t p lp cs' W ∧ sinp_add H R X Z cs C cs' ∧ (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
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
      show ?thesis using jrep_frame[OF jr f d] sinp_add.not_ok[where H=H and R=R and X=X and Z=Z, OF nok] nok by blast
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
                    show ?thesis using Exn e1 j2 h2 st sinp_add.sat[where H=H and R=R and X=X and Z=Z, OF okc inp nn] okc by auto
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
                      apply (rule runs_to_weaken[OF ac_tail_spec_s[OF j2 wf okc d0 inp nK jk kw tk xa2 va2]])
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
text ‹With the invariant of the result.›
corollary ms_solver_add_clause'_swf_inv:
  assumes jr: "jrep s p lp cs C" and wf: "swf H R X Z cs"
    and xa: "xsep s p lp (ptr_span acc)" and va: "IS_VALID(8 word) s acc"
  shows "ms_solver_add_clause' p lp acc ∙ s ⦃λr t. astep s p lp (ptr_span acc) t ∧
     ((r = Result 1 ∧ (∃cs' W. jrep t p lp cs' W ∧ sinp_add H R X Z cs C cs' ∧ swf H R X Z cs' ∧
         (heap_w8 t acc ≠ 0 ⟷ ok cs'))) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  by (rule runs_to_weaken[OF ms_solver_add_clause'_swf[OF jr wf xa va]]) (use sinp_add_swf[OF _ wf] in blast)


section ‹The input formula on the compacted view (analogue of ‹inp_add_API›)›

text ‹‹inp_prop_ok›/‹inp_add_API› (Input_Steps) for ‹sinp_add›: on the view
  ‹SD R› (lazily removed clauses dropped, the formula the simplifier sees),
  ‹AINV G› becomes ‹AINV (G @ [C])›.  In the unit case ‹spg_post› supplies
  ‹prel› on the view, and a conflict (‹SCM›) at level 0 refutes ‹G @ [C]›.›

lemma alpha_push_s:
  assumes dba: "db_refs cs ⊆ arefs (ar cs)" and al: "inp_alloc_ok' (ar cs) A' r Ks"
  shows "α (inp_push cs A' r) = (α cs)⦇orig := orig (α cs) @ [Ks]⦈"
proof -
  have F1: "clits (inp_push cs A' r) r' = clits cs r'" if "r' ∈ arefs (ar cs)" for r'
    using al that by (auto simp: inp_alloc_ok'_def clits_def cl_def)
  have F2: "clits (inp_push cs A' r) r = Ks" using al by (auto simp: inp_alloc_ok'_def clits_def cl_def)
  have "map (clits (inp_push cs A' r)) (cls cs) = map (clits cs) (cls cs)"
    "map (clits (inp_push cs A' r)) (lrn cs) = map (clits cs) (lrn cs)"
    using F1 dba by (auto simp: db_refs_def)
  then show ?thesis using F2 by (simp add: α_def rootlen_def)
qed

lemma attach_eff_SD: "attach_eff (SD R cs) r = SD R (attach_eff cs r)"
  by (simp add: attach_eff_def Simp_State.drop_refs_def Let_def clits_def cl_def)

theorem sinp_add_AINV:
  assumes st: "sinp_add H R X Z cs C cs'" and wf: "swf H R X Z cs" and d0: "tlim cs = []"
    and ai: "AINV F0 (SD R cs)"
  shows "AINV (F0 @ [C]) (SD R cs')"
  using st
proof cases
  case not_ok
  then show ?thesis using ai unsat_append by (simp add: AINV_def ainv_def)
next
  case (sat Cs)
  note W = swfD[OF wf]
  have n': "inp_normT cs Cs = None" using sat(4) inp_normC_T[OF W(1,2) inp_in_Cs(2)[OF sat(3)]] by simp
  have rt: "root (α (SD R cs)) = trail cs" using d0 by (simp add: α_def rootlen_def)
  have si: "solver_inv F0 (α (SD R cs))" using ai sat(2) by (simp add: AINV_def ainv_def)
  have ag: "∀σ. extends σ (root (α (SD R cs))) ⟶ clause_true σ C ⟷ models σ []"
    using inp_normT_props(1)[OF W(1,2) sat(3) n'] rt by simp
  have "solver_inv (F0 @ [C]) ((α (SD R cs))⦇orig := orig (α (SD R cs)) @ []⦈)" by (rule inv_add_clause[OF si ag])
  then show ?thesis using sat(1,2) by (simp add: AINV_def ainv_def)
next
  case (empty Cs)
  note W = swfD[OF wf]
  have n': "inp_normT cs Cs = Some []" using empty(4) inp_normC_T[OF W(1,2) inp_in_Cs(2)[OF empty(3)]] by simp
  have rt: "root (α (SD R cs)) = trail cs" using d0 by (simp add: α_def rootlen_def)
  have si: "solver_inv F0 (α (SD R cs))" using ai empty(2) by (simp add: AINV_def ainv_def)
  have ag: "∀σ. extends σ (trail cs) ⟶ ¬ clause_true σ C"
    using inp_normT_props(2)[OF W(1,2) empty(3) n'] by simp
  have u: "¬ satisfiable (F0 @ [C])"
  proof
    assume "satisfiable (F0 @ [C])"
    then obtain σ where m: "models σ F0" "clause_true σ C" by (auto simp: satisfiable_def)
    then have "extends σ (root (α (SD R cs)))" using si by (simp add: solver_inv_def)
    then show False using ag m(2) rt by simp
  qed
  then show ?thesis using empty(1) by (simp add: AINV_def ainv_def)
next
  case (unit Cs l)
  note W = swfD[OF wf] and V = wfcD[OF swf_wfcD[OF wf]]
  have n': "inp_normT cs Cs = Some [l]" using unit(4) inp_normC_T[OF W(1,2) inp_in_Cs(2)[OF unit(3)]] by simp
  note N = inp_normT_props[OF W(1,2) unit(3)]
  note NF = norm_facts_s[OF W(1,2) unit(3,4)]
  have pre: "enq_pre cs l" using NF(5) by simp
  have lok: "lit_ok l" using NF(4) by (auto intro: valid_lit_ok)
  have rt: "root (α (SD R cs)) = trail cs" using d0 by (simp add: α_def rootlen_def)
  have si: "solver_inv F0 (α (SD R cs))" using ai unit(1) by (simp add: AINV_def ainv_def)
  have dl0: "dl (SD R cs) = 0" using d0 by (simp add: dl_def)
  have ag: "∀σ. extends σ (root (α (SD R cs))) ⟶ clause_true σ C ⟷ lit_true σ l"
    using N(2)[OF n'] rt by (simp add: clause_true_def)
  have "solver_inv (F0 @ [C]) ((α (SD R cs))⦇root := root (α (SD R cs)) @ [l], trl := trl (α (SD R cs)) @ [l]⦈)"
    by (rule inp_inv_add_unit[OF si _ lok _ ag])
       (use root_eq_trail_dl0[OF dl0] enq_val_none[OF W(2) pre] in ‹simp_all add: α_def›)
  then have a1: "AINV (F0 @ [C]) (SD R (enq cs l cref_undef))"
    using unit(1) dl0 by (simp add: AINV_def ainv_def SD_comm enq_alpha[OF V(3)])
  obtain c'' cr where pp: "spg_post H R X Z (enq cs l cref_undef) c'' cr"
    and e: "cs' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)"
    using unit(5) by (auto simp: unit_res_s_def)
  note D = spg_postD[OF pp]
  have a2: "AINV (F0 @ [C]) (SD R c'')" using D(2) a1 by (simp add: prel_def)
  show ?thesis
  proof (cases "cr = cref_undef")
    case True then show ?thesis using e a2 by simp
  next
    case False
    then obtain qc where cm: "SCM H R X Z c'' cr qc" using D(3) by blast
    have C: "ok c''" "cr ∈ db_refs (SD R c'')" "∀l∈set (clits (SD R c'') cr). false_lit (SD R c'') l"
      using cm by (simp_all add: SCM_def CMv_def)
    have tl: "tlim (SD R c'') = []" using D(2) d0 by (simp add: prel_def)
    have u: "¬ satisfiable (F0 @ [C])"
      by (rule unsat_level0_conflict[OF a2 _ C(2) tl C(3)]) (use C(1) in simp)
    show ?thesis using e False u by (simp add: AINV_def ainv_def)
  qed
next
  case (long Cs Ks A' r)
  note W = swfD[OF wf]
  have n': "inp_normT cs Cs = Some Ks" using long(4) inp_normC_T[OF W(1,2) inp_in_Cs(2)[OF long(3)]] by simp
  have rt: "root (α (SD R cs)) = trail cs" using d0 by (simp add: α_def rootlen_def)
  have si: "solver_inv F0 (α (SD R cs))" using ai long(2) by (simp add: AINV_def ainv_def)
  have ag: "∀σ. extends σ (root (α (SD R cs))) ⟶ clause_true σ C ⟷ models σ [Ks]"
    using inp_normT_props(2)[OF W(1,2) long(3) n'] rt by simp
  have i2: "solver_inv (F0 @ [C]) ((α (SD R cs))⦇orig := orig (α (SD R cs)) @ [Ks]⦈)" by (rule inv_add_clause[OF si ag])
  have rn: "r ∉ arefs (ar cs)" using long(6) by (simp add: inp_alloc_ok'_def)
  have Ra0: "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using W(6) unfolding SW5_def by (elim conjE) assumption
  have rR: "r ∉ R" using rn Ra0 by blast
  have sdc: "SD R (inp_push cs A' r) = inp_push (SD R cs) A' r"
    using rR by (simp add: Simp_State.drop_refs_def inp_push_def)
  have dba: "db_refs (SD R cs) ⊆ arefs (ar (SD R cs))"
    using SW5_db_arefs[OF W(6)] by (auto simp: db_refs_drop db_refs_def)
  have al': "inp_alloc_ok' (ar (SD R cs)) A' r Ks" using long(6) by simp
  have "α (SD R cs') = (α (SD R cs))⦇orig := orig (α (SD R cs)) @ [Ks]⦈"
  proof -
    have "α (SD R cs') = α (attach_eff (SD R (inp_push cs A' r)) r)"
      by (simp only: long(1) attach_eff_SD)
    also have "… = α (inp_push (SD R cs) A' r)" by (simp only: attach_alpha sdc)
    finally show ?thesis using alpha_push_s[OF dba al'] by simp
  qed
  then show ?thesis using i2 long(1,2) by (simp add: AINV_def ainv_def)
qed


section ‹Connection to the simplifier view (‹linv_add› of Simp_Steps)›

text ‹Under ‹swf› the live original clauses of ‹Simp_Steps› are the clauses
  of the view ‹SD R›, so the current formula ‹scur› is the original part of
  ‹α (SD R cs)› plus its root units.›
lemma swf_live_SD:
  assumes w: "swf H R X Z (sb S)"
  shows "filter (slive S) (cls (sb S)) = cls (SD R (sb S))"
proof -
  note w5 = swfD(6)[OF w]
  have Ra0: "∀r∈R. r ∈ arefs (ar (sb S)) ∧ ¬ alive (ar (sb S)) r" using w5 unfolding SW5_def by (elim conjE) assumption
  have e: "slive S r ⟷ r ∉ R" if r: "r ∈ set (cls (sb S))" for r
  proof
    assume "slive S r" then show "r ∉ R" using Ra0 by (auto simp: slive_def)
  next
    assume "r ∉ R" then show "slive S r" using SW5_alive_cls[OF w5 r] r by (simp add: slive_def)
  qed
  show ?thesis unfolding drop_refs_simps by (rule filter_cong[OF refl]) (use e in blast)
qed

lemma scur_SD:
  assumes "swf H R X Z (sb S)"
  shows "scur S = orig (α (SD R (sb S))) @ units (root (α (SD R (sb S))))"
  using swf_live_SD[OF assms] by (simp add: scur_def α_def rootlen_def)

lemma models_scur:
  assumes "swf H R X Z (sb S)"
  shows "models σ (scur S) ⟷ models σ (orig (α (SD R (sb S)))) ∧ extends σ (root (α (SD R (sb S))))"
  by (simp add: scur_SD[OF assms])

text ‹The base step of ‹ms_simp_add_clause› (the ‹ms_solver_add_clause›
  call) on the simplifier state ‹S›: ‹swf› is kept, and the input-formula
  relation of ‹simp_inv› grows by ‹C› (via ‹linv_add›).  Hypotheses:
  ‹lent›, the learnt clauses are entailed by the current formula (in the
  simp phase there are none); ‹C›, the literals of ‹C› are valid and not
  eliminated (checked by the C code before the call); ‹fr› and ‹cur›, the
  frame and syntactic conditions of ‹linv_add› for the new view.  ‹fr›/‹cur›
  are not consequences of ‹spg_post›: propagation permutes clause literals
  and ‹prel› records neither the literal sets of the clauses nor ‹dec›
  (see the open items).›
theorem simp_add_base_inv:
  assumes st: "sinp_add H R X Z (sb S) C cs'" and wf: "swf H R X Z (sb S)" and d0: "tlim (sb S) = []"
    and si: "simp_inv F S"
    and lent: "∀r∈set (lrn (sb S)). scur S ⊨c clits (sb S) r"
    and C: "∀l∈set C. valid_lit (vn (sv S)) l ∧ lit_var l ∉ velim (sv S)"
    and fr: "vframe (sv S) (sv (S⦇sb := cs'⦈))" and cur: "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
  shows "swf H R X Z cs'"
    "ok cs' ⟹ linv (F @ [C]) (sv (S⦇sb := cs'⦈))"
    "¬ ok cs' ⟹ ¬ satisfiable (F @ [C])"
proof -
  let ?S' = "S⦇sb := cs'⦈"
  show wf': "swf H R X Z cs'" by (rule sinp_add_swf[OF st wf])
  have wfS': "swf H R X Z (sb ?S')" using wf' by simp
  have "(ok cs' ⟶ linv (F @ [C]) (sv ?S')) ∧ (¬ ok cs' ⟶ ¬ satisfiable (F @ [C]))"
  proof (cases "ok (sb S)")
    case False
    have e: "cs' = sb S" using st False by (cases rule: sinp_add.cases) auto
    have "¬ satisfiable F" using si False by (simp add: simp_inv_def)
    then show ?thesis using e False unsat_append by auto
  next
    case okS: True
    have li: "linv F (sv S)" using si okS by (simp add: simp_inv_def)
    note V = wfcD[OF swf_wfcD[OF wf]]
    have si0: "solver_inv (scur S) (α (SD R (sb S)))"
      unfolding solver_inv_def
    proof (intro conjI allI)
      show "models σ (scur S) ⟷ models σ (orig (α (SD R (sb S)))) ∧ extends σ (root (α (SD R (sb S))))" for σ
        by (rule models_scur[OF wf])
      show "∀C∈set (learnt (α (SD R (sb S)))). scur S ⊨c C" using lent by (auto simp: α_def)
      show "prefix (root (α (SD R (sb S)))) (trl (α (SD R (sb S))))" by (simp add: α_def take_is_prefix)
      show "trail_consistent (trl (α (SD R (sb S))))" by (rule alpha_trail_consistent[OF V(2)])
    qed
    have a0: "AINV (scur S) (SD R (sb S))" using si0 okS by (simp add: AINV_def ainv_def)
    note A = sinp_add_AINV[OF st wf d0 a0]
    have ent0: "F ⊨c D" if "D ∈ set (scur S)" for D using linvD(4)[OF li] that by (simp add: sv_def)
    show ?thesis
    proof (intro conjI impI)
      assume ok': "ok cs'"
      have si1: "solver_inv (scur S @ [C]) (α (SD R cs'))" using A ok' by (simp add: AINV_def ainv_def)
      have eq: "models σ (scur S @ [C]) ⟷ models σ (scur ?S')" for σ
        using si1 models_scur[OF wfS', of σ] by (simp add: solver_inv_def)
      show "linv (F @ [C]) (sv ?S')"
      proof (rule linv_add[OF li fr C _ _ cur])
        show "∀D∈set (vcur (sv ?S')). (vcur (sv S) @ [C]) ⊨c D"
          using eq by (auto simp: sv_def entails_def models_def)
        show "∀σ. models σ (vcur (sv ?S')) ⟶ models σ (vcur (sv S)) ∧ clause_true σ C"
          using eq by (simp add: sv_def)
      qed
    next
      assume nok: "¬ ok cs'"
      have u: "¬ satisfiable (scur S @ [C])" using A nok by (simp add: AINV_def ainv_def)
      show "¬ satisfiable (F @ [C])"
      proof
        assume "satisfiable (F @ [C])"
        then obtain σ where m: "models σ F" "clause_true σ C" by (auto simp: satisfiable_def)
        have "models σ (scur S)" using ent0 m(1) by (auto simp: entails_def models_def)
        then show False using u m(2) by (auto simp: satisfiable_def)
      qed
    qed
  qed
  then show "ok cs' ⟹ linv (F @ [C]) (sv ?S')" "¬ ok cs' ⟹ ¬ satisfiable (F @ [C])" by simp_all
qed


section ‹Frame and syntactic side conditions of ‹linv_add› (cases without propagation)›

lemma alpha_SD_long:
  assumes wf: "swf H R X Z cs" and al: "inp_alloc_ok' (ar cs) A' r Ks"
  shows "α (SD R (attach_eff (inp_push cs A' r) r)) = (α (SD R cs))⦇orig := orig (α (SD R cs)) @ [Ks]⦈"
proof -
  note W = swfD[OF wf]
  have rn: "r ∉ arefs (ar cs)" using al by (simp add: inp_alloc_ok'_def)
  have Ra0: "∀r∈R. r ∈ arefs (ar cs) ∧ ¬ alive (ar cs) r" using W(6) unfolding SW5_def by (elim conjE) assumption
  have rR: "r ∉ R" using rn Ra0 by blast
  have sdc: "SD R (inp_push cs A' r) = inp_push (SD R cs) A' r"
    using rR by (simp add: Simp_State.drop_refs_def inp_push_def)
  have dba: "db_refs (SD R cs) ⊆ arefs (ar (SD R cs))"
    using SW5_db_arefs[OF W(6)] by (auto simp: db_refs_drop db_refs_def)
  have al': "inp_alloc_ok' (ar (SD R cs)) A' r Ks" using al by simp
  have "α (SD R (attach_eff (inp_push cs A' r) r)) = α (attach_eff (SD R (inp_push cs A' r)) r)"
    by (simp only: attach_eff_SD)
  also have "… = α (inp_push (SD R cs) A' r)" by (simp only: attach_alpha sdc)
  finally show ?thesis using alpha_push_s[OF dba al'] by simp
qed

lemma sv_ok_upd: "sv (S⦇sb := (sb S)⦇ok := b⦈⦈) = sv S"
proof -
  have "slive (S⦇sb := (sb S)⦇ok := b⦈⦈) = slive S" by (simp add: fun_eq_iff slive_def cl_def)
  then show ?thesis by (simp add: sv_def scur_def selim_def sfroz_def sdec_def α_def rootlen_def cl_def clits_def)
qed

text ‹For every outcome of ‹sinp_add› except the unit case (which
  propagates), the hypotheses ‹fr› and ‹cur› of ‹simp_add_base_inv› hold.›
theorem sinp_add_fr_cur:
  assumes st: "sinp_add H R X Z (sb S) C cs'" and wf: "swf H R X Z (sb S)" and okS: "ok (sb S)"
    and li: "linv F (sv S)" and C: "∀l∈set C. valid_lit (vn (sv S)) l ∧ lit_var l ∉ velim (sv S)"
    and nu: "¬ (∃Cs l. inp_in (sb S) C Cs ∧ inp_normC (sb S) Cs = Some [l])"
  shows "vframe (sv S) (sv (S⦇sb := cs'⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
proof -
  have fr0: "vframe (sv S) (sv S)" using linvD(6)[OF li] by (auto simp: vframe_def)
  have cu0: "cur_ok (sv S) (vcur (sv S))" by (rule cur_ok_old[OF li subset_refl])
  have "vframe (sv S) (sv (S⦇sb := cs'⦈)) ∧ cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
    using st
  proof cases
    case not_ok then show ?thesis using okS by simp
  next
    case (sat Cs) then show ?thesis using fr0 cu0 by simp
  next
    case (empty Cs) then show ?thesis using fr0 cu0 sv_ok_upd[where S=S and b=False] by simp
  next
    case (unit Cs l) then show ?thesis using nu by blast
  next
    case (long Cs Ks A' r)
    note W = swfD[OF wf]
    note NF = norm_facts_s[OF W(1,2) long(3,4)]
    have wf': "swf H R X Z cs'" by (rule sinp_add_swf[OF st wf])
    have nd: "nv cs' = nv (sb S)" "dec cs' = dec (sb S)" using long(1) by (simp_all add: attach_eff_def Let_def)
    have fr: "vframe (sv S) (sv (S⦇sb := cs'⦈))"
      using fr0 nd by (simp add: vframe_def sv_def selim_def sfroz_def sdec_def)
    have al: "α (SD R cs') = (α (SD R (sb S)))⦇orig := orig (α (SD R (sb S))) @ [Ks]⦈"
      using alpha_SD_long[OF wf long(6)] long(1) by simp
    have vc: "vcur (sv (S⦇sb := cs'⦈)) = orig (α (SD R (sb S))) @ [Ks] @ units (root (α (SD R (sb S))))"
      using scur_SD[of H R X Z "S⦇sb := cs'⦈"] wf' al by (simp add: sv_def)
    have vc0: "vcur (sv S) = orig (α (SD R (sb S))) @ units (root (α (SD R (sb S))))"
      using scur_SD[OF wf] by (simp add: sv_def)
    have kok: "clause_ok (vn (sv S)) Ks ∧ (∀l∈set Ks. lit_var l ∉ velim (sv S))"
      using NF(1,3,4) C by (auto simp: clause_ok_def sv_def)
    have "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
      using cu0 kok unfolding cur_ok_def vc vc0 by auto
    then show ?thesis using fr by simp
  qed
  then show "vframe (sv S) (sv (S⦇sb := cs'⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))" by simp_all
qed

section ‹Frame and syntactic side conditions in the unit case›

lemma clause_ok_mset:
  assumes "mset D' = mset D" "clause_ok n D"
  shows "clause_ok n D'"
proof -
  have "mset (map lit_var D') = mset (map lit_var D)" using assms(1) by simp
  then have "distinct (map lit_var D') = distinct (map lit_var D)"
    by (metis distinct_count_atmost_1 set_mset_mset)
  moreover have "set D' = set D" using assms(1) by (metis set_mset_mset)
  ultimately show ?thesis using assms(2) by (simp add: clause_ok_def)
qed

text ‹The unit case: propagation from ‹enq cs l cref_undef›.  The clause
  part of the new current formula is the old one up to literal order
  (‹spg_post_frame›); the root units are the old ones, ‹l› (a literal of
  ‹C›) and the propagated literals, each the first literal of its reason
  clause in the view (W4 with ‹spg_post_tframe›).  Hypothesis ‹lel›: the
  learnt clauses avoid eliminated variables (a reason may be learnt).›
theorem sinp_add_unit_fr_cur:
  assumes wf: "swf H R X Z (sb S)" and d0: "tlim (sb S) = []"
    and li: "linv F (sv S)" and C: "∀l∈set C. valid_lit (vn (sv S)) l ∧ lit_var l ∉ velim (sv S)"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
    and inp: "inp_in (sb S) C Cs" and n: "inp_normC (sb S) Cs = Some [l]"
    and ur: "unit_res_s H R X Z (enq (sb S) l cref_undef) c'"
  shows "vframe (sv S) (sv (S⦇sb := c'⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := c'⦈)))"
proof -
  let ?cs = "sb S" and ?c1 = "enq (sb S) l cref_undef"
  obtain c'' cr where pp: "spg_post H R X Z ?c1 c'' cr"
    and e: "c' = (if cr = cref_undef then c'' else c''⦇ok := False⦈)" using ur by (auto simp: unit_res_s_def)
  let ?S'' = "S⦇sb := c''⦈"
  have sve: "sv (S⦇sb := c'⦈) = sv ?S''"
    using e sv_ok_upd[where S="?S''" and b=False] by (cases "cr = cref_undef") simp_all
  note W = swfD[OF wf]
  note NF = norm_facts_s[OF W(1,2) inp n]
  note FR = spg_post_frame[OF pp] and D = spg_postD[OF pp]
  have tf: "tframe ?c1 c''" by (rule spg_post_tframe[OF pp])
  have nv: "nv c'' = nv ?cs" and tl: "tlim c'' = []" using D(1) d0 by (simp_all add: prel_def enq_def)
  have dc: "dec c'' = dec ?cs" using FR(1) by (simp add: enq_def)
  have arf: "arefs (ar c'') = arefs (ar ?cs)" "alive (ar c'') = alive (ar ?cs)" using FR(2,3) by (simp_all add: enq_def)
  have msf: "∀r∈arefs (ar ?cs). mset (clits c'' r) = mset (clits ?cs r) ∧ c_mark (cl c'' r) = c_mark (cl ?cs r)"
    using FR(4) by (simp add: enq_def clits_def cl_def)
  have clq: "cls c'' = cls ?cs" "lrn c'' = lrn ?cs" using D(5,6) by (simp_all add: enq_def)
  have m7: "m7v (SD R c'')" using D(3) SPO_m7 SCM_m7 by blast
  note M = m7sD[OF m7]
  have fr0: "vframe (sv S) (sv S)" using linvD(6)[OF li] by (auto simp: vframe_def)
  show "vframe (sv S) (sv (S⦇sb := c'⦈))"
    unfolding sve using fr0 nv dc by (simp add: vframe_def sv_def selim_def sfroz_def sdec_def)
  have vnS: "vn (sv S) = nv ?cs" by (simp add: sv_def)
  have old: "clause_ok (nv ?cs) D ∧ (∀l∈set D. lit_var l ∉ velim (sv S))" if "D ∈ set (vcur (sv S))" for D
    using cur_ok_old[OF li subset_refl] that by (simp add: cur_ok_def sv_def)
  have sl: "slive ?S'' r ⟹ slive S r" for r
  proof -
    assume a: "slive ?S'' r"
    then have r: "r ∈ arefs (ar ?cs)" using arf by (auto simp: slive_def alive_def)
    show "slive S r" using a arf(2) msf r clq by (simp add: slive_def)
  qed
  have rt: "root (α c'') = trail c''" using tl by (simp add: α_def rootlen_def)
  have rt0: "root (α ?cs) = trail ?cs" using d0 by (simp add: α_def rootlen_def)
  have unit_ok: "valid_lit (nv ?cs) x ∧ lit_var x ∉ velim (sv S)" if x: "x ∈ set (trail c'')" for x
  proof -
    have vx: "valid_lit (nv ?cs) x" using M(2) x nv by (simp add: W1_def)
    obtain ys where tr: "trail c'' = trail ?cs @ [l] @ ys" using tf by (auto simp: tframe_def prefix_def enq_def)
    obtain i where i: "i < length (trail c'')" "x = trail c'' ! i" using x by (auto simp: in_set_conv_nth)
    consider (a) "x ∈ set (trail ?cs)" | (b) "x = l" | (c) "Suc (length (trail ?cs)) ≤ i"
      using i tr by (cases "i < length (trail ?cs)"; cases "i = length (trail ?cs)") (auto simp: nth_append)
    then show ?thesis
    proof cases
      case a
      have "[x] ∈ set (vcur (sv S))" using a rt0 by (simp add: sv_def scur_def units_def)
      then show ?thesis using old vx by simp
    next
      case b
      then show ?thesis using C NF(3) vx by simp
    next
      case c
      let ?r = "rsn c'' ! lit_var x"
      have nu: "?r ≠ cref_undef" using tf c i by (simp add: tframe_def enq_def)
      have w4: "W4 (SD R c'')" by (rule M(5))
      have rdb: "?r ∈ db_refs (SD R c'')" and r0: "clits c'' ?r ! 0 = x"
        using w4 i nu unfolding W4_def by (auto simp: clits_def cl_def)
      have l2: "2 ≤ length (clits c'' ?r)" using sW5_clause(1)[OF M(6) rdb] .
      have xin: "x ∈ set (clits c'' ?r)" proof -
        have "0 < length (clits c'' ?r)" using l2 by linarith
        then show ?thesis using r0 nth_mem by metis
      qed
      have ra: "?r ∈ arefs (ar ?cs)" using sW5_arefs[OF M(6) rdb] arf(1) by simp
      have xin0: "x ∈ set (clits ?cs ?r)" using xin msf ra by (metis set_mset_mset)
      have "?r ∈ set (cls ?cs) - R ∨ ?r ∈ set (lrn ?cs)" using rdb clq by (simp add: db_refs_drop)
      then show ?thesis
      proof
        assume rc: "?r ∈ set (cls ?cs) - R"
        have "?r ∈ set (cls (SD R ?cs))" using rc by simp
        then have "?r ∈ set (filter (slive S) (cls ?cs))" using swf_live_SD[OF wf] by simp
        then have "clits ?cs ?r ∈ set (vcur (sv S))" by (simp add: sv_def scur_def)
        then show ?thesis using old xin0 vx by blast
      next
        assume "?r ∈ set (lrn ?cs)"
        then show ?thesis using lel xin0 vx by blast
      qed
    qed
  qed
  show "cur_ok (sv S) (vcur (sv (S⦇sb := c'⦈)))"
    unfolding sve cur_ok_def
  proof
    fix D assume "D ∈ set (vcur (sv ?S''))"
    then consider (cl) r where "r ∈ set (cls c'')" "slive ?S'' r" "D = clits c'' r"
      | (u) x where "x ∈ set (trail c'')" "D = [x]"
      using rt by (auto simp: sv_def scur_def units_def)
    then show "clause_ok (vn (sv S)) D ∧ (∀l∈set D. lit_var l ∉ velim (sv S))"
    proof cases
      case (cl r)
      have s: "slive S r" by (rule sl[OF cl(2)])
      have ra: "r ∈ arefs (ar ?cs)" using cl(2) arf by (auto simp: slive_def alive_def)
      have "clits ?cs r ∈ set (vcur (sv S))" using s cl(1) clq(1) by (simp add: sv_def scur_def)
      then have o: "clause_ok (nv ?cs) (clits ?cs r) ∧ (∀l∈set (clits ?cs r). lit_var l ∉ velim (sv S))" by (rule old)
      have m: "mset (clits c'' r) = mset (clits ?cs r)" using msf ra by blast
      have "set (clits c'' r) = set (clits ?cs r)" using m by (metis set_mset_mset)
      then show ?thesis using clause_ok_mset[OF m] o cl(3) vnS by simp
    next
      case (u x)
      then show ?thesis using unit_ok[OF u(1)] vnS by (simp add: clause_ok_def)
    qed
  qed
qed


lemma inp_in_unique: "inp_in cs C Cs ⟹ inp_in cs C Cs' ⟹ Cs' = Cs"
  unfolding inp_in_def by (metis properties_for_sort)

text ‹‹fr› and ‹cur› for every outcome of ‹sinp_add› from a root-level
  state whose learnt clauses avoid eliminated variables.›
theorem sinp_add_fr_cur_all:
  assumes st: "sinp_add H R X Z (sb S) C cs'" and wf: "swf H R X Z (sb S)" and okS: "ok (sb S)"
    and d0: "tlim (sb S) = []"
    and li: "linv F (sv S)" and C: "∀l∈set C. valid_lit (vn (sv S)) l ∧ lit_var l ∉ velim (sv S)"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
  shows "vframe (sv S) (sv (S⦇sb := cs'⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
proof -
  have nu: "¬ (∃Cs' l. inp_in (sb S) C Cs' ∧ inp_normC (sb S) Cs' = Some [l])"
    if "inp_in (sb S) C Cs" "∀l. inp_normC (sb S) Cs ≠ Some [l]" for Cs
    using that inp_in_unique by blast
  have "vframe (sv S) (sv (S⦇sb := cs'⦈)) ∧ cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))"
    using st
  proof cases
    case not_ok then show ?thesis using okS by simp
  next
    case (sat Cs)
    have "¬ (∃Cs' l. inp_in (sb S) C Cs' ∧ inp_normC (sb S) Cs' = Some [l])" by (rule nu[OF sat(3)]) (use sat(4) in simp)
    then show ?thesis using sinp_add_fr_cur[OF st wf okS li C] by simp
  next
    case (empty Cs)
    have "¬ (∃Cs' l. inp_in (sb S) C Cs' ∧ inp_normC (sb S) Cs' = Some [l])" by (rule nu[OF empty(3)]) (use empty(4) in simp)
    then show ?thesis using sinp_add_fr_cur[OF st wf okS li C] by simp
  next
    case (unit Cs l)
    then show ?thesis using sinp_add_unit_fr_cur[OF wf d0 li C lel unit(3,4)] by simp
  next
    case (long Cs Ks A' r)
    have "¬ (∃Cs' l. inp_in (sb S) C Cs' ∧ inp_normC (sb S) Cs' = Some [l])" by (rule nu[OF long(3)]) (use long(4,5) in auto)
    then show ?thesis using sinp_add_fr_cur[OF st wf okS li C] by simp
  qed
  then show "vframe (sv S) (sv (S⦇sb := cs'⦈))" "cur_ok (sv S) (vcur (sv (S⦇sb := cs'⦈)))" by simp_all
qed

text ‹‹simp_add_base_inv› with ‹fr›/‹cur› discharged: from a root-level
  state whose learnt clauses are entailed and avoid eliminated variables,
  the base step keeps ‹swf› and the input-formula relation grows by ‹C›.›
corollary simp_add_base_step:
  assumes st: "sinp_add H R X Z (sb S) C cs'" and wf: "swf H R X Z (sb S)" and d0: "tlim (sb S) = []"
    and si: "simp_inv F S"
    and lent: "∀r∈set (lrn (sb S)). scur S ⊨c clits (sb S) r"
    and lel: "∀r∈set (lrn (sb S)). ∀l∈set (clits (sb S) r). lit_var l ∉ velim (sv S)"
    and C: "∀l∈set C. valid_lit (vn (sv S)) l ∧ lit_var l ∉ velim (sv S)"
  shows "swf H R X Z cs'"
    "ok cs' ⟹ linv (F @ [C]) (sv (S⦇sb := cs'⦈))"
    "¬ ok cs' ⟹ ¬ satisfiable (F @ [C])"
proof -
  have "swf H R X Z cs' ∧ (ok cs' ⟶ linv (F @ [C]) (sv (S⦇sb := cs'⦈))) ∧ (¬ ok cs' ⟶ ¬ satisfiable (F @ [C]))"
  proof (cases "ok (sb S)")
    case True
    have li: "linv F (sv S)" using si True by (simp add: simp_inv_def)
    note FC = sinp_add_fr_cur_all[OF st wf True d0 li C lel]
    note B = simp_add_base_inv[OF st wf d0 si lent C FC]
    show ?thesis using B by simp
  next
    case False
    have e: "cs' = sb S" using st False by (cases rule: sinp_add.cases) auto
    have "¬ satisfiable F" using si False by (simp add: simp_inv_def)
    then show ?thesis using e False wf unsat_append by auto
  qed
  then show "swf H R X Z cs'" "ok cs' ⟹ linv (F @ [C]) (sv (S⦇sb := cs'⦈))" "¬ ok cs' ⟹ ¬ satisfiable (F @ [C])"
    by simp_all
qed

end
