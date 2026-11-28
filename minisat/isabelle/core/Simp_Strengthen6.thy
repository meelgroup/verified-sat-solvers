(* SR3_DESIGN.md section 4 item 3, remaining steps b and d: the unit case at
   the simplifier level, the top-level spec of ms_simp_strengthen_clause' and
   the str_hyp bridge (Simp_Subsume). *)
theory Simp_Strengthen6
  imports Simp_Strengthen5 Simp_Strengthen3
begin

section ‹Caller cells of type ‹8 word› are not stack-free›

text ‹Generalisation of ‹ptr_valid_stack_free_disj› (Arena_Rep) from types of
  size > 1 to every type other than ‹stack_byte›: a stack-free byte is the
  root of a ‹stack_byte› footprint, which has no addressable field.›
lemma ptr_valid_stack_free_disj_gen:
  fixes p :: "'a::mem_type ptr"
  assumes v: "PTR_VALID('a) d p" and ns: "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
  shows "ptr_span p ∩ stack_free d = {}"
proof (rule ccontr)
  assume "ptr_span p ∩ stack_free d ≠ {}"
  then obtain x where x: "x ∈ ptr_span p" "x ∈ stack_free d" by blast
  from v obtain r path a where r: "root_ptr_valid_u r d a"
    "core.addressable_field r path (typ_uinfo_t TYPE('a))"
    "ptr_val p = a + of_nat (field_offset_untyped r path)"
    unfolding core.ptr_valid_def by (auto elim: core.ptr_valid_u.cases)
  have sp: "ptr_span p ⊆ {a ..+ size_td r}"
    using core.intvl_subset_of_addressable_field[OF r(2), of a] r(3)
    by (simp add: size_of_def typ_uinfo_t_def)
  have vr: "valid_root_footprint d a r" using r(1) by (simp add: root_ptr_valid_u_def)
  have sb: "valid_root_footprint d x (typ_uinfo_t TYPE(stack_byte))"
    using x(2) by (simp add: stack_free_def root_ptr_valid_def)
  have "x ∈ {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
    by (rule intvl_self) (simp add: size_of_tag[symmetric])
  then have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
    using x(1) sp by (auto simp: disjnt_def)
  then have ar: "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
    using valid_root_footprint_disjnt_or_eq[OF vr sb] by blast
  have "core.addressable_field (typ_uinfo_t TYPE(stack_byte)) path (typ_uinfo_t TYPE('a))" using r(2) ar by simp
  then show False
  proof (cases rule: core.addressable_field.cases)
    case addressable_field_refl then show ?thesis using ns by simp
  next
    case (addressable_field_step fs p0 p' u n)
    have "p0 ≠ []" using core.𝒯_not_nil[OF addressable_field_step(2)] addressable_field_step(3) by blast
    then show ?thesis using addressable_field_step(4)
      by (cases p0) (simp_all add: typ_uinfo_t_def typ_info_stack_byte)
  qed
qed

lemma w8_not_stack_byte: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)"
  by (simp add: typ_uinfo_t_def typ_info_stack_byte typ_info_word stack_byte_name_def)

lemma w8_valid_stack_free_disj: "IS_VALID(8 word) s p ⟹ ptr_span p ∩ stack_free (heap_typing s) = {}"
  by (rule ptr_valid_stack_free_disj_gen[OF _ w8_not_stack_byte]) simp

text ‹The out cell of ‹str_hyp› is a caller cell (‹ssloc›).›
lemma w8_ssloc:
  assumes v: "IS_VALID(8 word) s p" and d: "ptr_span p ∩ sr.ssfp s q = {}"
  shows "ssloc q s (ptr_span p)"
  using d ptr_valid_typed[OF v] w8_valid_stack_free_disj[OF v] by (auto simp: ssloc_def)

lemma nstep_smstep: "nstep q X s t = smstep q s X t"
  by (simp add: nstep_def smstep_def)

lemma spk_w8[simp]: "spk q s (heap_w8_update f s)"
  by (simp add: spk_def opk_def bak_def)

lemma tyk_simp_step_trans:
  assumes 1: "simp_step q s u" and 2: "tyk q u t"
  shows "tyk q s t"
  unfolding tyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: simp_step_def)
  have aB1: "a ∉ B1" using a b1(1) by (auto simp: sfresh_def)
  have tu: "heap_typing u a = heap_typing s a" using lframe_typing_out[OF b1(2)] a aB1 by blast
  have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
  have sf: "a ∉ stack_free (heap_typing u)"
    using a root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing s" "heap_typing u"] sp tu by (auto simp: stack_free_def)
  have "a ∉ sr.ssfp u q" using b1(3) a aB1 by blast
  then show "heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q)" using 2 a tu sf by (auto simp: tyk_def)
qed

text ‹A failure step of Simp_PFrame (no caller cells) with caller cells
  ‹X› outside the footprint.›
lemma fstep_fstepG:
  assumes f: "fstep q s t" and lo: "ssloc q s X"
  shows "fstepG q X s t"
proof -
  obtain s0 ss0 where r0: "sr.simp_rep s0 q ss0" and st: "simp_step q s s0" and b: "sstep s0 (bp q) {} t"
    using f by (auto simp: fstep_def)
  show ?thesis
    by (rule fstepG_base[OF r0 nstep_simp[OF st] xl_simp_step[OF st] b]) (use lo in ‹simp_all add: ssloc_def›)
qed

section ‹The unit case at the simplifier level›

lemma sc_unit_sk:
  fixes ini :: lifted_globals
  shows "sskeep q ini s ⟹ sc_unit x1 x2 x3 ∙ s ?⦃λ_ t. sskeep q ini t⦄"
  unfolding sc_unit_def sc_prop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply sk_alloc[where q=q and ini=ini, runs_to_vcg] skv[where q=q and ini=ini, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹sk?›)
  done

lemma sc_unit_ak: "akeep q inz s ⟹ sc_unit x1 x2 x3 ∙ s ?⦃λ_ t. akeep q inz t⦄"
  unfolding sc_unit_def sc_prop_def fold_ints_L fold_crefs_L fold_reals_L fold_watchers_L fold_watch_lists_L fold_allocations_L fold_occurrences_L
  supply ak_alloc[where q=q and inz=inz, runs_to_vcg] akv[where q=q and inz=inz, runs_to_vcg]
  apply runs_to_vcg
  apply (all ‹ak?›)
  done

lemma hooks_enq[simp]: "hooks (enq cs u r) = hooks cs"
  by (simp add: enq_def)

definition sc_upost :: "int ⇒ nat ⇒ 64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ lit ⇒ cst ⇒
                        8 word ptr ⇒ (8 word option, unit) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "sc_upost L B H R X Z q S u c2 out res t ⟷
     (res = Exn 1 ∧ lit_neg u ∈ set (trail (sb S)) ∧ heap_w8 t out = 0 ∧ sr.simp_rep t q S) ∨
     (lit_neg u ∉ set (trail (sb S)) ∧
       ((res = Exn 0 ∧ Dead t (bp q)) ∨
        (res = Result () ∧ (∃c3 cr. sr.simp_rep t q (S⦇sb := c3⦈) ∧ SPropagateE.spg_post (exB L B R c2) H R X Z c2 c3 cr ∧
           heap_w8 t out = (if cr = cref_undef then 1 else 0) ∧
           (cr = cref_undef ⟶ swfB L B H R X Z c3 ∧ qh c3 = length (trail c3)) ∧ (cr ≠ cref_undef ⟶ swf_m7 H R X Z c3)))))"

lemma sc_unit_simp:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q S" and k: "sskeep q inz s" and w: "swfB L B H R X Z (sb S)" and okc: "ok (sb S)"
    and r0: "tlim (sb S) = []"
    and cr: "clause_rep s c cv" and cl1: "c_lits cv = [u]" and vu: "valid_lit (nv (sb S)) u"
    and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
    and c2: "c2 = (if u ∈ set (trail (sb S)) then sb S else enq (sb S) u cref_undef)"
  shows "sc_unit (bp q) out c ∙ s ⦃λres t. sskeep q inz t ∧ nstep q (ptr_span out) s t ∧ spk q s t ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ IS_VALID(8 word) t out ∧ fstepG q (ptr_span out) s t ∧
     sc_upost L B H R X Z q S u c2 out res t⦄"
proof -
  note rb = sr.simp_rep_base[OF r]
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF k])
  have dO: "ptr_span out ∩ sr.sofp s q = {}" by (rule ssloc_sofp[OF lo])
  have dS: "ptr_span out ∩ sr.scfp s q SOcc = {}" using dO sr.scfp_sofp[OF r, of SOcc] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF sc_unit_ak[OF akeep_refl[OF sd]]
                  sc_unit_spec[OF rb w okc r0 cr cl1 vu ssloc_sloc[OF lo] vo c2]]])
    subgoal premises P for res t
    proof -
      have ak: "akeep q s t" and st: "sstep s (bp q) (ptr_span out) t"
        and ty: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" and vt: "IS_VALID(8 word) t out" using P by simp_all
      have kt: "sskeep q s t" by (rule akeep_sskeep[OF ak])
      have ki: "sskeep q inz t" by (rule sskeep_trans[OF k kt])
      have ns: "nstep q (ptr_span out) s t" using sstep_smstep[OF r st dO] by (simp add: nstep_smstep)
      have pk: "spk q s t" using sstep_opk[OF r st dS] akeep_bak[OF ak] by (simp add: spk_def)
      have RA: "sr.simp_rep t q (S⦇sb := c'⦈)" if "solver_rep t (bp q) c'" "hooks c' = hooks (sb S)" for c'
        by (rule rep_after[OF r st dO sskeep_ssded[OF kt] that])
      have hc2: "hooks c2 = hooks (sb S)" using c2 by simp
      have post: "sc_upost L B H R X Z q S u c2 out res t"
        using P[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
      proof (elim disjE conjE)
        assume a: "res = Exn 1" "lit_neg u ∈ set (trail (sb S))" "heap_w8 t out = 0" "solver_rep t (bp q) (sb S)"
        show ?thesis using a RA[OF a(4) refl] by (simp add: sc_upost_def)
      next
        assume a: "lit_neg u ∉ set (trail (sb S))" "sc_ppost L B H R X Z c2 (bp q) out res t"
        show ?thesis using a(2) unfolding sc_ppost_def
        proof (elim disjE conjE exE)
          assume "res = Exn 0" "Dead t (bp q)" then show ?thesis using a(1) by (simp add: sc_upost_def)
        next
          fix c3 cr assume b: "res = Result ()" "solver_rep t (bp q) c3" "SPropagateE.spg_post (exB L B R c2) H R X Z c2 c3 cr"
            "heap_w8 t out = (if cr = cref_undef then 1 else 0)"
            "cr = cref_undef ⟶ swfB L B H R X Z c3 ∧ qh c3 = length (trail c3)" "cr ≠ cref_undef ⟶ swf_m7 H R X Z c3"
          have "hooks c3 = hooks c2" using SPropagateE.spg_postD(1)[OF b(3)] by (simp add: prel_def)
          then show ?thesis using a(1) b RA[OF b(2)] hc2 unfolding sc_upost_def by metis
        qed
      qed
      have fG: "fstepG q (ptr_span out) s t"
        by (rule fstepG_base[OF r nstep_refl _ st subset_refl]) (use lo in ‹simp add: ssloc_def›)
      show ?thesis using ki ns pk ty vt post fG by simp
    qed
    done
qed

section ‹The body of ‹ms_simp_strengthen_clause'› after the queue insert›

definition sc_tail :: "8 word ptr ⇒ MsClause_C ptr ⇒ MsSolver_C ptr ⇒ (8 word, 8 word, lifted_globals) exn_monad" where
  "sc_tail out clause bs ≡ do {
     guard (λs. IS_VALID(8 word) s out);
     modify (heap_w8_update (λh. h(out := 1)));
     guard (λs. IS_VALID(MsClause_C) s clause);
     condition (λs. lsize s clause = 1) (sc_unit bs out clause) skip;
     throw 1
   }"

definition sc_body :: "MsSimpSolver_C ptr ⇒ 32 word ⇒ MsLit_C ⇒ 8 word ptr ⇒ MsClause_C ptr ⇒ MsSolver_C ptr ⇒
                       (8 word, lifted_globals) res_monad" where
  "sc_body solver reference literal out clause bs ≡
     finally (do {
       condition (λs. lsize s clause = 2) (sc_two solver reference literal clause bs) (sc_long solver reference literal clause bs);
       sc_tail out clause bs
     })"

lemma sc_fold2: "ms_simp_strengthen_clause' q r lt out = do {
  guard (λs. IS_VALID(MsSimpSolver_C) s q);
  base ← return (bp q);
  guard (λs. IS_VALID(MsSolver_C) s base);
  condition (λs. failed_C (heap_MsSolver_C s base) ≠ 0)
    (solver_fail' base)
    (condition (λs. MsIntVec_C.size_C (trail_lim_C (heap_MsSolver_C s base)) ≠ 0)
       (solver_fail' base)
       (condition (λs. use_simplification_C (heap_MsSimpSolver_C s q) = 0)
          (solver_fail' base)
          (do {
             clause ← gets_the (ms_arena_get' (sar base) r);
             condition (λs. clause = NULL)
               (solver_fail' base)
               (do {
                  guard (λs. IS_VALID(MsClause_C) s clause);
                  condition (λs. lsize s clause < 2)
                    (solver_fail' base)
                    (condition (λs. lit_of lt < 0)
                       (solver_fail' base)
                       (condition (λs. MsIntVec_C.size_C (n_occ_C (heap_MsSimpSolver_C s q)) ≤ SCAST(32 signed → 64) (x_C lt))
                          (solver_fail' base)
                          (do {
                             ret'_Bool'1 ← ms_queue_insert' (sque q) r;
                             condition (λs. ret'_Bool'1 = 0)
                               (solver_fail' base)
                               (do {
                                  guard (λs. IS_VALID(MsClause_C) s clause);
                                  sc_body q r lt out clause base
                                })
                           })))
                })
           })))
  }"
  unfolding sc_fold sc_body_def sc_tail_def by (rule refl)

text ‹The success outcomes of ‹sc_body› (‹S›: the state after the queue insert).›
definition sb_post :: "int ⇒ nat ⇒ 64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ MsSimpSolver_C ptr ⇒ sst ⇒ 32 word ⇒ lit ⇒
                       8 word ptr ⇒ lifted_globals ⇒ bool" where
  "sb_post L B H R X Z q S x l out t ⟷
     (3 ≤ length (clits (sb S) x) ∧ heap_w8 t out = 1 ∧
       (∃HS IX. length IX ≤ nv (sb S) ∧
          sr.simp_rep t q ((occ_remove_eff (S⦇sb := strl_eff (sb S) x l⦈) (lit_var l) x)
              ⦇s_nocc := (s_nocc S)[nat l := s_nocc S ! nat l - 1], s_eheap := HS, s_eix := IX⦈))) ∨
     (length (clits (sb S) x) = 2 ∧ (∃ss1 res. rml (clits (sb S) x) (nv (sb S)) S ss1 ∧ res ≠ Exn 0 ∧
       sc_upost L B H (insert x R) X Z q (ss1⦇sb := str_eff (remove_eff (sb S) x) x l⦈)
         (clits (str_eff (remove_eff (sb S) x) x l) x ! 0)
         (if clits (str_eff (remove_eff (sb S) x) x l) x ! 0 ∈ set (trail (sb S)) then str_eff (remove_eff (sb S) x) x l
          else enq (str_eff (remove_eff (sb S) x) x l) (clits (str_eff (remove_eff (sb S) x) x l) x ! 0) cref_undef)
         out res t))"

lemma nstep_tyk:
  assumes st: "nstep q X s t" and l: "ssloc q s X" and ty: "∀a∈X. heap_typing t a = heap_typing s a"
  shows "tyk q s t"
  unfolding tyk_def
proof (intro allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B1"
    using st by (auto simp: nstep_def)
  have aB1: "a ∉ B1" using a b1(1) by (auto simp: sfresh_def)
  have tu: "heap_typing t a = heap_typing s a"
    using lframe_typing_out[OF b1(2)] a aB1 ty by (cases "a ∈ X") auto
  have "a ∉ sr.ssfp t q" using b1(3) a aB1 by blast
  then show "heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q)" using tu sr.sfp_ssfp[of t q] by blast
qed

lemma tyk_out: "tyk q s t ⟹ ssloc q s X ⟹ ∀a∈X. heap_typing t a = heap_typing s a"
  by (auto simp: tyk_def ssloc_def)

lemma sc_body_spec:
  fixes inz :: lifted_globals
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and okc: "ok (sb ss)"
    and xl: "slive ss x" and sm: "small L (sb ss) x" and ll: "lit_of lt = lit_neg y" and lC: "lit_neg y ∈ set (clits (sb ss) x)"
    and S: "S = ss⦇s_queue := s_queue ss @ [x]⦈"
    and r: "sr.simp_rep s q S" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and c: "c = cpt s (sar (bp q)) (ar (sb ss)) x"
    and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "sc_body q x lt out c (bp q) ∙ s ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing s a) ∧
     ((res = Result 0 ∧ tyk q s t ∧ fstepG q (ptr_span out) s t ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ nstep q (ptr_span out) s t ∧ IS_VALID(8 word) t out ∧ spk q s t ∧
       sb_post L B H R X Z q S x (lit_of lt) out t))⦄"
proof -
  let ?cs = "sb ss" and ?C = "clits (sb ss) x" and ?l = "lit_of lt" and ?p = "bp q"
  define Q where "Q = (λ(v::8 word) t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing s a) ∧
     ((v = 0 ∧ tyk q s t ∧ fstepG q (ptr_span out) s t ∧ Dead t (bp q)) ∨
      (v = 1 ∧ nstep q (ptr_span out) s t ∧ IS_VALID(8 word) t out ∧ spk q s t ∧
       sb_post L B H R X Z q S x (lit_of lt) out t)))"
  note W = simp_wfBD[OF w]
  note WF = simp_wfB_facts[OF w us]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note XL = swfB_live[OF W(1) xR]
  have lC': "?l ∈ set ?C" using lC ll by simp
  have vl: "valid_lit (nv ?cs) ?l" using XL(5) lC' by blast
  have l0: "0 ≤ ?l" "lit_var ?l < nv ?cs" using vl by (simp_all add: valid_lit_def lit_ok_def)
  have nv30: "nv ?cs < 2^30" using swfBD(1)[OF W(1)] by (simp add: W0_def ms_int_max_def)
  have LL: "length (s_nocc ss) = 2 * nv ?cs" "length (s_eix ss) ≤ nv ?cs" using WF(5) us by (simp_all add: simp_lens_def)
  have O: "length (s_occ ss) = nv ?cs" using WF(1) by (auto simp: occ_inv_def dest: occ_okD(1))
  have O2: "nv ?cs ≤ length (s_frozen ss)" "nv ?cs ≤ length (s_elim ss)" using WF(4) by (simp_all add: slen_ok_def)
  have sS: "sb S = ?cs" "s_nocc S = s_nocc ss" "s_eix S = s_eix ss" "s_occ S = s_occ ss" "s_frozen S = s_frozen ss"
    "s_elim S = s_elim ss" "s_use_simp S" using S us by simp_all
  have sd: "sdisj q s" by (rule sskeep_sdisj[OF k])
  have AR: "arena_rep s (sar ?p) (ar ?cs)" using solver_rep_arena[OF sr.simp_rep_base[OF r]] sS by simp
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have cr0: "clause_rep s c (cl ?cs x)" using arena_rep_cpt_w2(1)[OF AR aw XL(3)] c by (simp add: cl_def)
  have ls: "unat (lsize s c) = length ?C" using clause_cells(1)[OF cr0] by (simp add: clits_def)
  have l2e: "(lsize s c = 2) = (length ?C = 2)" using ls by (simp add: word_unat_eq_iff)
  have WR: "IS_VALID(8 word) t out ∧ sr.simp_rep (heap_w8_update (λh. h(out := 1)) t) q S1 ∧
       nstep q (ptr_span out) s (heap_w8_update (λh. h(out := 1)) t) ∧ sskeep q inz (heap_w8_update (λh. h(out := 1)) t) ∧
       ssloc q (heap_w8_update (λh. h(out := 1)) t) (ptr_span out) ∧ IS_VALID(8 word) (heap_w8_update (λh. h(out := 1)) t) out ∧
       heap_w8 (heap_w8_update (λh. h(out := 1)) t) out = 1 ∧
       (∀a∈ptr_span out. heap_typing (heap_w8_update (λh. h(out := 1)) t) a = heap_typing s a)"
    if rt: "sr.simp_rep t q S1" and st: "simp_step q s t" and kt: "sskeep q inz t" for t S1
  proof -
    let ?t = "heap_w8_update (λh. h(out := 1)) t"
    have st0: "smstep q s {} t" by (rule simp_step_smstep[OF st])
    note SC = smstep_cell[OF st0 lo]
    have vt: "IS_VALID(8 word) t out" and lt: "ssloc q t (ptr_span out)" and tyt: "∀a∈ptr_span out. heap_typing t a = heap_typing s a"
      using SC vo by simp_all
    note OW = out_write_step[OF sr.simp_rep_base[OF rt] ssloc_sloc[OF lt], of 1]
    have k1: "sskeep q t ?t" by (rule sskeep_w8[OF sskeep_refl[OF sskeep_sdisj[OF kt]]])
    have r1: "sr.simp_rep ?t q (S1⦇sb := sb S1⦈)"
      by (rule rep_after[OF rt OW[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lt] sskeep_ssded[OF k1] OW[THEN conjunct1] refl])
    have m1: "smstep q t (ptr_span out) ?t" using sstep_smstep[OF rt OW[THEN conjunct2, THEN conjunct1] ssloc_sofp[OF lt]] by simp
    have ns: "nstep q (ptr_span out) s ?t" using smstep_trans0[OF st0 m1] by (simp add: nstep_smstep)
    have ty1: "∀a∈ptr_span out. heap_typing ?t a = heap_typing t a" by simp
    have l1: "ssloc q ?t (ptr_span out)" by (rule ssloc_step[OF m1 ty1 lt])
    show ?thesis using vt r1 ns sskeep_trans[OF kt k1] l1 tyt by simp
  qed
  have w1: "swfB L B H R X Z (sb S)" "x ∈ set (cls (sb S))" "tlim (sb S) = []" "c = cpt s (sar (bp q)) (ar (sb S)) x"
    "length (s_nocc S) = 2 * nv (sb S)" "length (s_eix S) ≤ nv (sb S)"
    using W(1) xR(1) W(3) c LL sS by simp_all
  have o1: "s_use_simp S ⟹ length (s_occ S) = nv (sb S) ∧ nv (sb S) ≤ length (s_frozen S) ∧ nv (sb S) ≤ length (s_elim S)"
    using O O2 sS by simp
  have G: "sc_body q x lt out c (bp q) ∙ s ⦃λres t. ∀v. res = Result v ⟶ Q v t⦄"
    unfolding sc_body_def
    apply runs_to_vcg
    subgoal premises P2
    proof -
      have L2: "length ?C = 2" using P2 l2e by simp
      note U = str_unit_c1[OF w xl L2 lC refl]
      let ?c1 = "str_eff (remove_eff ?cs x) x (lit_neg y)"
      let ?u = "clits (str_eff (remove_eff ?cs x) x (lit_neg y)) x ! 0"
      let ?c2 = "if ?u ∈ set (trail ?cs) then ?c1 else enq ?c1 ?u cref_undef"
      note TS = sc_two_simp[OF r k ed w1(1,2) xR(2) w1(3,4,5,6) o1, of lt]
      show ?thesis
        apply (rule runs_to_weaken[OF TS])
         apply assumption
        subgoal premises T for res t
        proof (cases "res = Result ()")
          case False
          then have e: "res = Exn 0" and ty: "tyk q s t" "Dead t (bp q)" and kt: "sskeep q inz t" and fs: "fstep q s t"
            using T by auto
          show ?thesis using e ty kt tyk_out[OF ty(1) lo] fstep_fstepG[OF fs lo] by (simp add: Q_def)
        next
          case True
          obtain ss1 where st: "simp_step q s t" and pt: "spk q s t" and kt: "sskeep q inz t"
            and rm: "rml ?C (nv ?cs) S ss1" and r1: "sr.simp_rep t q (ss1⦇sb := ?c1⦈)"
            using T True sS ll by auto
          note WT = WR[OF r1 st kt]
          let ?t = "heap_w8_update (λh. h(out := 1)) t"
          have rt: "sr.simp_rep ?t q (ss1⦇sb := ?c1⦈)" and kt1: "sskeep q inz ?t" and lt1: "ssloc q ?t (ptr_span out)"
            and vt1: "IS_VALID(8 word) ?t out" and vt: "IS_VALID(8 word) t out" and nt1: "nstep q (ptr_span out) s ?t"
            and tyt1: "∀a∈ptr_span out. heap_typing ?t a = heap_typing s a" using WT by simp_all
          have rb1: "solver_rep ?t (bp q) ?c1" using sr.simp_rep_base[OF rt] by simp
          have aw1: "arena_wf' (ar ?c1)" by (rule SW5_arena[OF swfBD(6)[OF U(7)]])
          have xa1: "x ∈ arefs (ar ?c1)" using U(17) XL(3) by simp
          have bk: "aslots ?t (sar (bp q)) = aslots s (sar (bp q))" using pt by (simp add: spk_def bak_def)
          have sr1: "map s_ref (a_slots (ar ?c1)) = map s_ref (a_slots (ar ?cs))"
            using sref_str[of "remove_eff ?cs x" x "lit_neg y"] sref_remove[of ?cs x] by simp
          have cc: "c = cpt ?t (sar (bp q)) (ar ?c1) x" using c bk aidx_cong[OF sr1] by (simp add: cpt_def)
          have cr1: "clause_rep ?t c (cl ?c1 x)" using arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rb1] aw1 xa1] cc by (simp add: cl_def)
          have cl1: "c_lits (cl ?c1 x) = [?u]" using U(1) by (simp add: clits_def)
          have ls1: "lsize ?t c = 1" using clause_cells(1)[OF cr1] cl1 by (simp add: word_unat_eq_iff)
          have vu: "valid_lit (nv ?c1) ?u" using U(6) U(11) by simp
          have ok1: "ok ?c1" using U(15) okc by simp
          have c2e: "?c2 = (if ?u ∈ set (trail (sb (ss1⦇sb := ?c1⦈))) then sb (ss1⦇sb := ?c1⦈) else enq (sb (ss1⦇sb := ?c1⦈)) ?u cref_undef)"
            using U(13) by simp
          have h: "swfB L B H (insert x R) X Z (sb (ss1⦇sb := ?c1⦈))" "ok (sb (ss1⦇sb := ?c1⦈))"
            "tlim (sb (ss1⦇sb := ?c1⦈)) = []" "valid_lit (nv (sb (ss1⦇sb := ?c1⦈))) ?u" using U(7,14) ok1 vu by simp_all
          note UN = sc_unit_simp[OF rt kt1 h(1-3) cr1 cl1 h(4) lt1 vt1 c2e]
          show ?thesis
            unfolding True
            apply simp
            unfolding sc_tail_def
            apply runs_to_vcg
            subgoal by (rule vt)
            subgoal using clause_rep_valid[OF cr1] by simp
            subgoal
              apply (rule runs_to_weaken[OF UN])
              subgoal premises P for r u
              proof -
                have ku: "sskeep q inz u" and n2: "nstep q (ptr_span out) ?t u" and p2: "spk q ?t u"
                  and ty2: "∀a∈ptr_span out. heap_typing u a = heap_typing ?t a" and vu2: "IS_VALID(8 word) u out"
                  and fu: "fstepG q (ptr_span out) ?t u"
                  using P by simp_all
                note up = P(2)[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
                have nsu: "nstep q (ptr_span out) s u" by (rule nstep_trans[OF nt1 n2]) (use lt1 in ‹simp add: ssloc_def›)
                have psu: "spk q s u" using spk_trans[OF spk_trans[OF pt spk_w8] p2] .
                have tyu: "∀a∈ptr_span out. heap_typing u a = heap_typing s a" using ty2 tyt1 by simp
                have tku: "tyk q s u" by (rule nstep_tyk[OF nsu lo tyu])
                show ?thesis
                proof (cases "r = Exn 0")
                  case True
                  then have "Dead u (bp q)" using up by (auto simp: sc_upost_def)
                  moreover have "fstepG q (ptr_span out) s u"
                    by (rule fstepG_preS[OF nt1 _ fu subset_refl]) (use lt1 in ‹simp add: ssloc_def›)
                  ultimately show ?thesis using True ku tyu tku by (simp add: Q_def)
                next
                  case False
                  have SB: "sb_post L B H R X Z q S x (lit_of lt) out u"
                    unfolding sb_post_def ll sS(1)
                    apply (rule disjI2, rule conjI, rule L2, rule exI[of _ ss1], rule exI[of _ r])
                    using rm False up sS by simp
                  have Q1: "Q 1 u" using ku tyu nsu vu2 psu SB by (simp add: Q_def)
                  have rc: "r = Exn 1 ∨ r = Result ()" using up False by (auto simp: sc_upost_def)
                  show ?thesis using rc Q1 by (elim disjE; simp; runs_to_vcg; simp)
                qed
              qed
              done
            subgoal using ls1 by simp
            done
        qed
        done
    qed
    subgoal premises P3
    proof -
      have L3: "3 ≤ length ?C" using P3 l2e XL(4) by simp
      let ?c1 = "strl_eff ?cs x ?l"
      have h3: "3 ≤ length (clits (sb S) x)" "small L (sb S) x" "bfree L B R (sb S)" "0 ≤ lit_of lt" "lit_var (lit_of lt) < nv (sb S)"
        "nv (sb S) < 2^30" "length (s_occ S) = nv (sb S)" "nv (sb S) ≤ length (s_frozen S)" "nv (sb S) ≤ length (s_elim S)"
        using L3 sm W(4) l0 nv30 O O2 sS by simp_all
      note TL = sc_long_simp[OF r k ed w1(1,2) xR(2) h3(1) w1(3) h3(2,3,4,5) w1(4) sS(7) w1(5,6) h3(6,7,8,9)]
      note SL = swfB_strengthen_long[OF W(1) xR L3 W(3) sm W(4), of ?l]
      note CE = str_cl_eff[OF aw XL(3), where l="?l"]
      have aw1: "arena_wf' (ar ?c1)" by (rule SW5_arena[OF swfBD(6)[OF SL(2)]])
      have xa1: "x ∈ arefs (ar ?c1)" using CE(3) XL(3) by simp
      have cl1: "clits ?c1 x = remove1 ?l ?C" using CE(5)[OF XL(3)] by (simp add: strl_cl)
      have lc1: "2 ≤ length (clits ?c1 x)" using cl1 L3 lC' by (simp add: length_remove1)
      have sr1: "map s_ref (a_slots (ar ?c1)) = map s_ref (a_slots (ar ?cs))" using sref_str[of ?cs x ?l] by simp
      show ?thesis
        apply (rule runs_to_weaken[OF TL])
        subgoal premises T for res t
        proof (cases "res = Result ()")
          case False
          then have e: "res = Exn 0" and ty: "tyk q s t" "Dead t (bp q)" and kt: "sskeep q inz t" and fs: "fstep q s t"
            using T by auto
          show ?thesis using e ty kt tyk_out[OF ty(1) lo] fstep_fstepG[OF fs lo] by (simp add: Q_def)
        next
          case True
          obtain HS IX where st: "simp_step q s t" and pt: "spk q s t" and kt: "sskeep q inz t" and lx: "length IX ≤ nv (sb S)"
            and r1: "sr.simp_rep t q ((occ_remove_eff (S⦇sb := strl_eff (sb S) x ?l⦈) (lit_var ?l) x)
                       ⦇s_nocc := (s_nocc S)[nat ?l := s_nocc S ! nat ?l - 1], s_eheap := HS, s_eix := IX⦈)"
            using T True by auto
          note WT = WR[OF r1 st kt]
          let ?t = "heap_w8_update (λh. h(out := 1)) t"
          have rt: "sr.simp_rep ?t q ((occ_remove_eff (S⦇sb := strl_eff (sb S) x ?l⦈) (lit_var ?l) x)
                       ⦇s_nocc := (s_nocc S)[nat ?l := s_nocc S ! nat ?l - 1], s_eheap := HS, s_eix := IX⦈)"
            and kt1: "sskeep q inz ?t" and vt1: "IS_VALID(8 word) ?t out" and vt: "IS_VALID(8 word) t out"
            and nt1: "nstep q (ptr_span out) s ?t" and w81: "heap_w8 ?t out = 1"
            and tyt1: "∀a∈ptr_span out. heap_typing ?t a = heap_typing s a" using WT by simp_all
          have rb1: "solver_rep ?t (bp q) ?c1" using sr.simp_rep_base[OF rt] sS by (simp add: occ_remove_eff_def)
          have bk: "aslots ?t (sar (bp q)) = aslots s (sar (bp q))" using pt by (simp add: spk_def bak_def)
          have cc: "c = cpt ?t (sar (bp q)) (ar ?c1) x" using c bk aidx_cong[OF sr1] by (simp add: cpt_def)
          have cr1: "clause_rep ?t c (cl ?c1 x)" using arena_rep_cpt_w2(1)[OF solver_rep_arena[OF rb1] aw1 xa1] cc by (simp add: cl_def)
          have ls1: "lsize ?t c ≠ 1" using clause_cells(1)[OF cr1] lc1 by (auto simp: word_unat_eq_iff clits_def)
          have SB: "sb_post L B H R X Z q S x (lit_of lt) out ?t"
            unfolding sb_post_def using h3(1) w81 lx rt by blast
          have Q1: "Q 1 ?t" using kt1 tyt1 nt1 vt1 spk_trans[OF pt spk_w8] SB by (simp add: Q_def)
          show ?thesis
            unfolding True
            apply simp
            unfolding sc_tail_def
            apply runs_to_vcg
            subgoal by (rule vt)
            subgoal using clause_rep_valid[OF cr1] by simp
            subgoal using ls1 by simp
            subgoal using Q1 by simp
            done
        qed
        done
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF G]) (auto simp: Q_def)
qed

section ‹The top-level spec of ‹ms_simp_strengthen_clause'››

theorem ms_simp_strengthen_clause'_specB:
  fixes inz :: lifted_globals
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and okc: "ok (sb ss)"
    and xl: "slive ss x" and sm: "small L (sb ss) x" and ll: "lit_of lt = lit_neg y" and lC: "lit_neg y ∈ set (clits (sb ss) x)"
    and r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and vo: "IS_VALID(8 word) s out" and dout: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_strengthen_clause' q x lt out ∙ s ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing s a) ∧
     ((res = Result 0 ∧ tyk q s t ∧ fstepG q (ptr_span out) s t ∧ Dead t (bp q)) ∨
      (res = Result 1 ∧ nstep q (ptr_span out) s t ∧ IS_VALID(8 word) t out ∧ spk q s t ∧
       sb_post L B H R X Z q (ss⦇s_queue := s_queue ss @ [x]⦈) x (lit_of lt) out t))⦄"
proof -
  let ?cs = "sb ss" and ?S = "ss⦇s_queue := s_queue ss @ [x]⦈"
  define Q where "Q = (λ(v::8 word) t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing s a) ∧
     ((v = 0 ∧ tyk q s t ∧ fstepG q (ptr_span out) s t ∧ Dead t (bp q)) ∨
      (v = 1 ∧ nstep q (ptr_span out) s t ∧ IS_VALID(8 word) t out ∧ spk q s t ∧
       sb_post L B H R X Z q ?S x (lit_of lt) out t)))"
  have lo: "ssloc q s (ptr_span out)" by (rule w8_ssloc[OF vo dout])
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls ?cs)" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note XL = swfB_live[OF W(1) xR]
  note rb = sr.simp_rep_base[OF r]
  have AR: "arena_rep s (sar (bp q)) (ar ?cs)" by (rule solver_rep_arena[OF rb])
  have aw: "arena_wf' (ar ?cs)" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have get: "ms_arena_get' (sar (bp q)) x s = Some (cpt s (sar (bp q)) (ar ?cs) x)"
    using ms_arena_get'_spec_w2[OF AR aw] XL(3) by simp
  have cr0: "clause_rep s (cpt s (sar (bp q)) (ar ?cs) x) (cl ?cs x)"
    using arena_rep_cpt_w2(1)[OF AR aw XL(3)] by (simp add: cl_def)
  have FA: "Q 0 t" if "sskeep q inz t" "sfailed q ss s t" for t
  proof -
    have st: "simp_step q s t" and rt: "sr.simp_rep t q (sfail ss)" using that(2) by (simp_all add: sfailed_def)
    have "Dead t (bp q)" using DeadI[OF sr.simp_rep_base[OF rt]] by simp
    moreover have "fstepG q (ptr_span out) s t" by (rule fstepG_sfailedX[OF that(2)]) (use lo in ‹simp add: ssloc_def›)
    ultimately show ?thesis using that(1) simp_step_tyk[OF st] tyk_out[OF simp_step_tyk[OF st] lo] by (simp add: Q_def)
  qed
  have G: "ms_simp_strengthen_clause' q x lt out ∙ s ⦃λres t. ∀v. res = Result v ⟶ Q v t⦄"
    unfolding sc_fold2
    supply solver_fail'_skf[OF r k, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sr.simp_rep_valid[OF r])
    subgoal by (rule solver_rep_valid[OF rb])
    subgoal for t by (rule FA)
    subgoal for t by (rule FA)
    subgoal for t by (rule FA)
    apply (rule exI[of _ "cpt s (sar (bp q)) (ar ?cs) x"])
    apply (rule conjI)
    subgoal using get by simp
    apply runs_to_vcg
    subgoal for t by (rule FA)
    subgoal using clause_rep_valid[OF cr0] by simp
    subgoal for t by (rule FA)
    subgoal for t by (rule FA)
    subgoal for t by (rule FA)
    apply (rule runs_to_weaken[OF simp_queue_insert[OF r k, of x]])
    subgoal premises P for res t
    proof -
      have kt: "sskeep q inz t" and st: "simp_step q s t" using P by simp_all
      have st0: "smstep q s {} t" by (rule simp_step_smstep[OF st])
      note SC = smstep_cell[OF st0 lo]
      have lt: "ssloc q t (ptr_span out)" and vt: "IS_VALID(8 word) t out"
        and tyt: "∀a∈ptr_span out. heap_typing t a = heap_typing s a" using SC vo by simp_all
      show ?thesis
      proof (cases "res = Result 1")
        case False
        then have e: "res = Result 0" and rt: "sr.simp_rep t q ss" using P by auto
        show ?thesis unfolding e
          apply simp
          apply (rule solver_fail'_skf[OF rt kt])
          subgoal premises F for u
          proof -
            have su: "simp_step q t u" and ru: "sr.simp_rep u q (sfail ss)" using F(2) by (simp_all add: sfailed_def)
            have st2: "simp_step q s u" by (rule simp_step_trans[OF st su])
            have "Dead u (bp q)" using DeadI[OF sr.simp_rep_base[OF ru]] by simp
            moreover have "fstepG q (ptr_span out) s u"
              by (rule fstepG_preS[OF nstep_simp[OF st] _ fstepG_sfailedX[OF F(2)] subset_refl]) (use lt in ‹simp_all add: ssloc_def›)
            ultimately show ?thesis using F(1) simp_step_tyk[OF st2] tyk_out[OF simp_step_tyk[OF st2] lo] by (simp add: Q_def)
          qed
          done
      next
        case True
        obtain A where rt: "sr.simp_rep t q ?S" and fr: "lframe A s t" and dO: "A ∩ sr.scfp s q SOcc = {}"
          and dB: "A ∩ sfp s (bp q) = {}" using P True by auto
        have pt: "spk q s t" using opk_lframe[OF r fr dO] bak_lframe[OF fr dB] by (simp add: spk_def)
        have cc: "cpt s (sar (bp q)) (ar ?cs) x = cpt t (sar (bp q)) (ar (sb ss)) x"
          using bak_lframe[OF fr dB] by (simp add: cpt_def bak_def)
        have ARt: "arena_rep t (sar (bp q)) (ar ?cs)" using solver_rep_arena[OF sr.simp_rep_base[OF rt]] by simp
        have crt: "clause_rep t (cpt s (sar (bp q)) (ar ?cs) x) (cl ?cs x)"
          using arena_rep_cpt_w2(1)[OF ARt aw XL(3)] cc by (simp add: cl_def)
        have cpe: "cpt s (sar (bp q)) (ar ?cs) x = cpt s (PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])) (ar ?cs) x" by simp
        note SB = sc_body_spec[OF w us okc xl sm ll lC refl rt kt ed cc lt vt, unfolded cpe]
        show ?thesis unfolding True
          apply simp
          apply runs_to_vcg
          subgoal using clause_rep_valid[OF crt] by simp
          apply (rule runs_to_weaken[OF SB])
          subgoal premises R for v u
          proof -
            have ku: "sskeep q inz u" and tyu: "∀a∈ptr_span out. heap_typing u a = heap_typing s a" using R tyt by simp_all
            have C: "(v = Result 0 ∧ tyk q t u ∧ fstepG q (ptr_span out) t u ∧ Dead u (bp q)) ∨
                     (v = Result 1 ∧ nstep q (ptr_span out) t u ∧ IS_VALID(8 word) u out ∧ spk q t u ∧
                      sb_post L B H R X Z q ?S x (lit_of lt) out u)" using R by simp
            from C show ?thesis
            proof (elim disjE conjE)
              assume a: "v = Result 0" "tyk q t u" "fstepG q (ptr_span out) t u" "Dead u (bp q)"
              have "fstepG q (ptr_span out) s u"
                by (rule fstepG_preS[OF nstep_simp[OF st] _ a(3) subset_refl]) (use lt in ‹simp add: ssloc_def›)
              then show ?thesis using a ku tyu tyk_simp_step_trans[OF st a(2)] by (simp add: Q_def)
            next
              assume a: "v = Result 1" "nstep q (ptr_span out) t u" "IS_VALID(8 word) u out" "spk q t u"
                "sb_post L B H R X Z q ?S x (lit_of lt) out u"
              have "nstep q (ptr_span out) s u" by (rule nstep_trans[OF nstep_simp[OF st] a(2)]) (use lt in ‹simp add: ssloc_def›)
              then show ?thesis using a ku tyu spk_trans[OF pt a(4)] by (simp add: Q_def)
            qed
          qed
          done
      qed
    qed
    done
  show ?thesis by (rule runs_to_weaken[OF G]) (auto simp: Q_def)
qed

section ‹The bridge: ‹str_hyp› (Simp_Subsume) holds›

theorem str_hyp_holds: "str_hyp q L H F X Z"
  unfolding str_hyp_def
proof (intro allI impI)
  fix s ss and inz :: lifted_globals and B R x v D outp
  assume r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct" and w: "simp_wfB L B H F R X Z ss"
    and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss" and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)"
    and Bt: "B ≤ length (trail (sb ss))" and xl: "slive ss x" and sm: "small L (sb ss) x"
    and D1: "D ∈ set (scur ss)" and D2: "lit_of v ∈ set D" and lC: "lit_neg (lit_of v) ∈ set (clits (sb ss) x)"
    and D3: "set D - {lit_of v} ⊆ set (clits (sb ss) x)"
    and vo: "IS_VALID(8 word) s outp" and dout: "ptr_span outp ∩ sr.ssfp s q = {}"
  let ?y = "lit_of v" and ?cs = "sb ss" and ?C = "clits (sb ss) x" and ?S = "ss⦇s_queue := s_queue ss @ [x]⦈"
  have ll: "lit_of (ms_lit_neg' v) = lit_neg ?y" by (rule ms_lit_neg'_spec)
  note SP = ms_simp_strengthen_clause'_specB[OF w us okc xl sm ll lC r k ed vo dout]
  show "ms_simp_strengthen_clause' q x (ms_lit_neg' v) outp ∙ s ⦃λres t. sskeep q inz t ∧
       (∀x∈ptr_span outp. heap_typing t x = heap_typing s x) ∧
       ((res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ pk q s t ∧
         ((heap_w8 t outp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' x (lit_of v))) ∨
          (heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')))) ∨
        (res = Result 0 ∧ dfr q s t ∧
         (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)))⦄"
  proof (rule runs_to_weaken[OF SP])
    fix res t
    assume P: "sskeep q inz t ∧ (∀a∈ptr_span outp. heap_typing t a = heap_typing s a) ∧
      ((res = Result 0 ∧ tyk q s t ∧ fstepG q (ptr_span outp) s t ∧ Dead t (bp q)) ∨
       (res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ spk q s t ∧
        sb_post L B H R X Z q ?S x (lit_of (ms_lit_neg' v)) outp t))"
    have kt: "sskeep q inz t" and ty: "∀a∈ptr_span outp. heap_typing t a = heap_typing s a" using P by simp_all
    have C: "(res = Result 0 ∧ tyk q s t ∧ fstepG q (ptr_span outp) s t ∧ Dead t (bp q)) ∨
       (res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ spk q s t ∧
        sb_post L B H R X Z q ?S x (lit_neg ?y) outp t)" using P ll by simp
    from C show "sskeep q inz t ∧ (∀x∈ptr_span outp. heap_typing t x = heap_typing s x) ∧
       ((res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ pk q s t ∧
         ((heap_w8 t outp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' x (lit_of v))) ∨
          (heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')))) ∨
        (res = Result 0 ∧ dfr q s t ∧
         (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)))"
    proof (elim disjE conjE)
      assume a: "res = Result 0" "tyk q s t" "fstepG q (ptr_span outp) s t" "Dead t (bp q)"
      have "dfr q s t" using a(2,4) by (simp add: dfr_def tyk_def)
      then show ?thesis using a kt ty by (simp add: tyk_def)
    next
      assume a: "res = Result 1" "nstep q (ptr_span outp) s t" "IS_VALID(8 word) t outp" "spk q s t"
        "sb_post L B H R X Z q ?S x (lit_neg ?y) outp t"
      have pk: "pk q s t" by (rule spk_pk[OF a(4)])
      have M: "(heap_w8 t outp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' x (lit_of v))) ∨
          (heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss'))"
        using a(5) unfolding sb_post_def
      proof (elim disjE conjE exE)
        fix HS IX
        assume l3: "3 ≤ length (clits (sb ?S) x)" and o1: "heap_w8 t outp = 1" and lx: "length IX ≤ nv (sb ?S)"
          and rt: "sr.simp_rep t q ((occ_remove_eff (?S⦇sb := strl_eff (sb ?S) x (lit_neg ?y)⦈) (lit_var (lit_neg ?y)) x)
              ⦇s_nocc := (s_nocc ?S)[nat (lit_neg ?y) := s_nocc ?S ! nat (lit_neg ?y) - 1], s_eheap := HS, s_eix := IX⦈)"
        let ?S2 = "(occ_remove_eff ((ss⦇s_queue := s_queue ss @ [x]⦈)⦇sb := strl_eff (sb ss) x (lit_neg ?y)⦈) (lit_var (lit_neg ?y)) x)
                 ⦇s_nocc := (s_nocc ss)[nat (lit_neg ?y) := s_nocc ss ! nat (lit_neg ?y) - 1], s_eheap := HS, s_eix := IX⦈"
        have l3': "3 ≤ length ?C" and lx': "length IX ≤ nv ?cs" using l3 lx by simp_all
        note LG = str_long_logic[OF w us okc xl sm l3' D1 D2 lC D3 lx' refl, where HS=HS]
        have rt': "sr.simp_rep t q ?S2" using rt by simp
        show ?thesis
          apply (rule disjI1)
          using o1 rt' LG by (auto intro!: exI[of _ ?S2] exI[of _ R])
      next
        fix ss1 res'
        assume l2: "length (clits (sb ?S) x) = 2" and rm: "rml (clits (sb ?S) x) (nv (sb ?S)) ?S ss1" and ne: "res' ≠ Exn 0"
          and up: "sc_upost L B H (insert x R) X Z q (ss1⦇sb := str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)⦈)
              (clits (str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)) x ! 0)
              (if clits (str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)) x ! 0 ∈ set (trail (sb ?S))
               then str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)
               else enq (str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)) (clits (str_eff (remove_eff (sb ?S) x) x (lit_neg ?y)) x ! 0) cref_undef)
              outp res' t"
        let ?c1 = "str_eff (remove_eff ?cs x) x (lit_neg ?y)"
        let ?u = "clits ?c1 x ! 0"
        let ?c2 = "if ?u ∈ set (trail ?cs) then ?c1 else enq ?c1 ?u cref_undef"
        have l2': "length ?C = 2" and rm': "rml ?C (nv ?cs) ?S ss1" using l2 rm by simp_all
        note U = str_unit_c1[OF w xl l2' lC refl]
        have sbS: "sb ?S = ?cs" by simp
        have up': "sc_upost L B H (insert x R) X Z q (ss1⦇sb := ?c1⦈) ?u ?c2 outp res' t" using up unfolding sbS .
        show ?thesis using up' unfolding sc_upost_def
        proof (elim disjE conjE exE)
          assume b: "res' = Exn 1" "lit_neg ?u ∈ set (trail (sb (ss1⦇sb := ?c1⦈)))" "heap_w8 t outp = 0"
            "sr.simp_rep t q (ss1⦇sb := ?c1⦈)"
          have nf: "lit_neg ?u ∈ set (trail ?cs)" using b(2) U(13) by simp
          note UF = str_unit_false[OF w us okc xl l2' D1 D2 lC D3 rm' refl nf]
          show ?thesis using b(3,4) UF by blast
        next
          assume "lit_neg ?u ∉ set (trail (sb (ss1⦇sb := ?c1⦈)))" "res' = Exn 0" "Dead t (bp q)"
          then show ?thesis using ne by simp
        next
          fix c3 cr
          assume b: "lit_neg ?u ∉ set (trail (sb (ss1⦇sb := ?c1⦈)))" "res' = Result ()" "sr.simp_rep t q ((ss1⦇sb := ?c1⦈)⦇sb := c3⦈)"
            "SPropagateE.spg_post (exB L B (insert x R) ?c2) H (insert x R) X Z ?c2 c3 cr"
            "heap_w8 t outp = (if cr = cref_undef then 1 else 0)"
            "cr = cref_undef ⟶ swfB L B H (insert x R) X Z c3 ∧ qh c3 = length (trail c3)"
            "cr ≠ cref_undef ⟶ swf_m7 H (insert x R) X Z c3"
          have nf: "lit_neg ?u ∉ set (trail ?cs)" using b(1) U(13) by simp
          have r3: "sr.simp_rep t q (ss1⦇sb := c3⦈)" using b(3) by simp
          have pu: "cr = cref_undef ⟹ swfB L B H (insert x R) X Z c3" and pc: "cr ≠ cref_undef ⟹ swf_m7 H (insert x R) X Z c3"
            and pq: "cr = cref_undef ⟹ qh c3 = length (trail c3)"
            using b(6,7) by simp_all
          note UP = str_unit_prop[OF w us okc ln xl l2' D1 D2 lC D3 rm' Bt refl nf refl b(4) pu pc pq]
          show ?thesis
          proof (cases "cr = cref_undef")
            case True
            have "simp_wfB L B H F (insert x R) X Z (ss1⦇sb := c3⦈) ∧ ok c3 ∧ strk ss (ss1⦇sb := c3⦈) x ?y"
              using UP(1) True by blast
            then show ?thesis using b(5) True r3 by (auto intro!: exI[of _ "ss1⦇sb := c3⦈"] exI[of _ "insert x R"])
          next
            case False
            have "¬ satisfiable F ∧ simp_wf_full H F (insert x R) X Z (okF (ss1⦇sb := c3⦈)) ∧ ukeep ss (ss1⦇sb := c3⦈)"
              using UP(2) False by blast
            then show ?thesis using b(5) False r3 by (auto intro!: exI[of _ "ss1⦇sb := c3⦈"])
          qed
        qed
      qed
      show ?thesis using a(1,2,3) pk M kt ty by simp
    qed
  qed
qed

text ‹The same with the failure frame (‹str_hypN›).›
theorem str_hypN_holds: "str_hypN q L H F X Z"
  unfolding str_hypN_def
  apply (intro allI impI)
  subgoal premises P
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF
          runs_to_partial_of_runs_to[OF ms_simp_strengthen_clause'_specB[OF P(4,5,8,10,11) ms_lit_neg'_spec P(14,1,2,3,16,17)]]
          str_hyp_holds[unfolded str_hyp_def, rule_format, OF P(1-17)]]])
       auto
  done

end
