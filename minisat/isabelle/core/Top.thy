(* Top-level theorems of the MiniSAT C-port verification: memory safety
   (no guard failure, total runs_to), termination, SAT and UNSAT soundness of
   a client call sequence of the verified C entry points
     ms_solver_init; n x ms_solver_new_var; m x ms_solver_add_clause;
     ms_solver_solve_limited; ms_solver_release
   composed at the AutoCorres2 level (no handwritten solver model).
   The search-loop contract search_hyp (Solve.thy) is an explicit
   hypothesis; it is discharged by Search3 (search_hyp_holds). *)
theory Top
  imports Release Input2 Solve Assign4
begin

section ‹Pure facts: every created variable is a decision variable›

text ‹The client creates its variables with ‹eligible = true›, so every
  variable is a decision variable (precondition ‹dv› of
  ‹ms_solver_add_clause'_API›).  Propagation (‹pg_rel›) does not state
  that ‹decision› is unchanged; it keeps ‹nv› and the counter ‹dec_vars›,
  and W10 ties ‹dec_vars› to the number of decision variables.›
definition alldec :: "cst ⇒ bool" where
  "alldec cs ⟷ (∀v<nv cs. dec cs ! v = 1)"

lemma alldec_init: "alldec cs_init"
  by (simp add: alldec_def cs_init_def)

lemma alldec_count:
  assumes wf: "solver_wf cs"
  shows "alldec cs ⟷ dec_vars (ctr cs) = of_nat (nv cs)"
proof -
  have W0: "W0 cs" and W10: "W10 cs" using solver_wfD[OF wf] by simp_all
  have nb: "nv cs < 2 ^ 64" using W0 by (simp add: W0_def ms_int_max_def)
  have c: "dec_vars (ctr cs) = of_nat (card {v. v < nv cs ∧ dec cs ! v = 1})" using W10 by (simp add: W10_def)
  have sub: "{v. v < nv cs ∧ dec cs ! v = 1} ⊆ {..<nv cs}" by auto
  have cle: "card {v. v < nv cs ∧ dec cs ! v = 1} ≤ nv cs"
    using card_mono[OF _ sub] by simp
  show ?thesis
  proof
    assume "alldec cs"
    then have "{v. v < nv cs ∧ dec cs ! v = 1} = {..<nv cs}" by (auto simp: alldec_def)
    then show "dec_vars (ctr cs) = of_nat (nv cs)" using c by simp
  next
    assume e: "dec_vars (ctr cs) = of_nat (nv cs)"
    have "card {v. v < nv cs ∧ dec cs ! v = 1} = nv cs"
      using e c of_nat_inj[of "card {v. v < nv cs ∧ dec cs ! v = 1}" "nv cs", where 'a=64] cle nb by simp
    then have "{v. v < nv cs ∧ dec cs ! v = 1} = {..<nv cs}"
      using card_subset_eq[OF _ sub] by simp
    then show "alldec cs" unfolding alldec_def by blast
  qed
qed

lemma inp_add_nv_dv:
  assumes st: "inp_add pg_rel cs C cs'"
  shows "nv cs' = nv cs ∧ dec_vars (ctr cs') = dec_vars (ctr cs)"
  using st
proof cases
  case (unit Cs l)
  then obtain cr where "pg_post (enq cs l cref_undef) cs' cr" by (auto simp: pg_rel_def)
  from pg_postD(1,3)[OF this] show ?thesis by (auto simp: prel_def enq_def)
next
  case (unit_confl Cs l c' cr qc)
  then obtain cr' where "pg_post (enq cs l cref_undef) c' cr'" by (auto simp: pg_rel_def)
  from pg_postD(1,3)[OF this] show ?thesis using unit_confl(1) by (auto simp: prel_def enq_def)
next
  case (long Cs K A' r)
  then show ?thesis by (simp add: attach_eff_def Let_def inp_push_def)
qed simp_all

lemma inp_add_alldec:
  assumes st: "inp_add pg_rel cs C cs'" and wf: "solver_wf cs" and wf': "solver_wf cs'" and a: "alldec cs"
  shows "alldec cs'"
  using inp_add_nv_dv[OF st] alldec_count[OF wf] alldec_count[OF wf'] a by simp

lemma new_var_alldec:
  assumes a: "alldec cs" and l: "length (dec cs) = nv cs"
  shows "alldec (new_var cs sg True a' tc sd H IX)"
  using a l by (auto simp: alldec_def new_var_def set_dec_def new_var_raw_def nth_list_update nth_append less_Suc_eq)

lemma new_var_API:
  assumes api: "API F0 cs"
    and wf: "solver_wf (new_var cs sg e a tc sd H IX)" and ai: "AINV F0 (new_var cs sg e a tc sd H IX)"
    and dc: "DC (new_var cs sg e a tc sd H IX)"
  shows "API F0 (new_var cs sg e a tc sd H IX)"
  using assms by (simp add: API_def new_var_def set_dec_def new_var_raw_def)

section ‹The client frame›

text ‹A client step: only the solver footprint, the caller region ‹X›, and
  blocks ‹B› that were unallocated (or free stack) at the start may change.
  Unlike ‹sstep›, ‹X› is protected (in the ‹sfresh› base), so steps compose
  even if a callee retypes its output cell.›
definition cstep :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "cstep s p X t ≡ ∃B. sfresh s (sfp s p ∪ X) B ∧ lframe (sfp s p ∪ X ∪ B) s t ∧ sfp t p ⊆ sfp s p ∪ X ∪ B"

lemma cstep_refl [simp]: "cstep s p X s"
  unfolding cstep_def by (rule exI[of _ "{}"]) simp

lemma cstep_mono: "cstep s p X t ⟹ X ⊆ Y ⟹ cstep s p Y t"
  unfolding cstep_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma sstep_cstep: "sstep s p X t ⟹ cstep s p X t"
  unfolding sstep_def cstep_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma astep_cstep: "astep s p lp X t ⟹ cstep s p (int.fp s lp ∪ X) t"
  unfolding astep_def cstep_def afp_def
  apply (elim exE conjE)
  subgoal for B
    apply (rule exI[of _ B])
    apply (intro conjI)
      apply (erule sfresh_mono; blast)
     apply (erule lframe_mono; blast)
    by blast
  done

lemma cstep_trans:
  assumes 1: "cstep s p X t" and 2: "cstep t p X u"
  shows "cstep s p X u"
proof -
  obtain B1 where b1: "sfresh s (sfp s p ∪ X) B1" "lframe (sfp s p ∪ X ∪ B1) s t" "sfp t p ⊆ sfp s p ∪ X ∪ B1"
    using 1 by (auto simp: cstep_def)
  obtain B2 where b2: "sfresh t (sfp t p ∪ X) B2" "lframe (sfp t p ∪ X ∪ B2) t u" "sfp u p ⊆ sfp t p ∪ X ∪ B2"
    using 2 by (auto simp: cstep_def)
  have f: "sfresh s (sfp s p ∪ X) (B1 ∪ B2)"
    by (rule sfresh_trans_step[where X="{}" and F'="sfp t p ∪ X", OF b1(1) _ _ b2(1)]) (use b1 in auto)
  have l: "lframe (sfp s p ∪ X ∪ (B1 ∪ B2)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  show ?thesis unfolding cstep_def using f l b1(3) b2(3) by blast
qed

lemma cstep_trans_mono: "cstep s p X t ⟹ cstep t p Y u ⟹ Y ⊆ X ⟹ cstep s p X u"
  by (blast intro: cstep_trans cstep_mono)

text ‹Caller pieces ‹Z› outside the region ‹X› of a solver step keep their
  typing and contents.›
lemma sstep_keep:
  assumes st: "sstep s p X t" and l: "xloc s p Z" and d: "X ∩ Z = {}"
  shows "xloc t p Z ∧ (∃A. lframe A s t ∧ A ∩ Z = {})"
proof -
  obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B ∪ X) s t" using st by (auto simp: sstep_def)
  have dj: "(sfp s p ∪ B ∪ X) ∩ Z = {}" using b(1) l d by (auto simp: sfresh_def xloc_def)
  have ty: "∀x∈Z. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  show ?thesis using xloc_step[OF st l ty] b(2) dj by blast
qed

lemma astep_keep:
  assumes st: "astep s p lvp Y t" and l: "xsep s p lvp X" and d: "Y ∩ X = {}"
  shows "xsep t p lvp X ∧ (∃A. lframe A s t ∧ A ∩ X = {})"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "lframe (afp s p lvp ∪ B ∪ Y) s t" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  have dj: "(afp s p lvp ∪ B ∪ Y) ∩ X = {}" using b(1) l d by (auto simp: sfresh_def xsep_def)
  have ty: "∀x∈X. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "xsep t p lvp X"
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) l1 ty x by auto
  qed
  then show ?thesis using b(2) dj by blast
qed

text ‹Pairwise disjoint caller pieces.›
primrec pdisj :: "addr set list ⇒ bool" where
  "pdisj [] = True"
| "pdisj (X # Xs) = (X ∩ ⋃ (set Xs) = {} ∧ pdisj Xs)"

section ‹Creating the variables›

text ‹One ‹ms_solver_new_var(solver, true, true, &vars[i])› per output
  cell, as the DIMACS parser does (‹c/minisat_io.c›, ‹read_clause›); the
  client stops at the first failure.  Each call has its own output cell:
  the callee frame (‹sstep› with the cell in its region) does not promise
  that the cell keeps its typing, so a reused cell would lose its validity
  precondition.›
primrec new_vars :: "MsSolver_C ptr ⇒ 32 signed word ptr list ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "new_vars p [] = return 1"
| "new_vars p (q # qs) = do { r ← ms_solver_new_var' p 1 1 q; if r = 0 then return 0 else new_vars p qs }"

abbreviation ospan :: "32 signed word ptr list ⇒ addr set" where
  "ospan qs ≡ ⋃q∈set qs. ptr_span (outp q)"

lemma new_vars_spec:
  assumes "solver_rep s p cs" "API F0 cs" "alldec cs" "nv cs + length qs < (ms_int_max - 1) div 2"
    "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)" "pdisj (map (λq. ptr_span (outp q)) qs)"
    "xloc s p (ospan qs)"
  shows "new_vars p qs ∙ s ⦃λr t. cstep s p (ospan qs) t ∧
     ((r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ API F0 c' ∧ alldec c' ∧ nv c' = nv cs + length qs)) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  using assms
proof (induction qs arbitrary: s cs)
  case Nil
  show ?case using Nil by simp (runs_to_vcg; auto)
next
  case (Cons q qs)
  let ?Z = "ospan qs" and ?O = "ptr_span (outp q)"
  have wf: "solver_wf cs" and ai: "AINV F0 cs" and dc: "DC cs" using Cons.prems(2) by (simp_all add: API_def)
  have ro: "root_ptr_valid (heap_typing s) (outp q)" using Cons.prems(5) by simp
  have xo: "xloc s p ?O" and xz: "xloc s p ?Z" using Cons.prems(7) by (auto simp: xloc_def)
  have dz: "?O ∩ ?Z = {}" using Cons.prems(6) by simp
  have dl: "length (dec cs) = nv cs" using solver_wfD(1)[OF wf] by (simp add: W0_def)
  have nb: "Suc (nv cs) < (ms_int_max - 1) div 2" using Cons.prems(4) by simp
  note S = ms_solver_new_var'_wf[OF Cons.prems(1) wf ai order.refl order.refl ro xo]
  show ?case
    unfolding new_vars.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have st: "sstep s p ?O t" using P by simp
      obtain A where xz': "xloc t p ?Z" and fA: "lframe A s t" and dA: "A ∩ ?Z = {}"
        using sstep_keep[OF st xz dz] by blast
      have ro': "∀q'∈set qs. root_ptr_valid (heap_typing t) (outp q')"
      proof
        fix q' assume q': "q' ∈ set qs"
        have "∀x∈ptr_span (outp q'). heap_typing t x = heap_typing s x"
          using lframe_typing_out[OF fA] dA q' by blast
        then show "root_ptr_valid (heap_typing t) (outp q')"
          by (rule root_ptr_valid_ty[OF Cons.prems(5)[rule_format, OF list.set_intros(2)[OF q']]])
      qed
      have c1: "cstep s p (ospan (q # qs)) t" by (rule cstep_mono[OF sstep_cstep[OF st]]) auto
      consider (ok) a tc sd H IX where "r = Result 1" "solver_rep t p (new_var cs True True a tc sd H IX)"
          "nv (new_var cs True True a tc sd H IX) = Suc (nv cs)" "AINV F0 (new_var cs True True a tc sd H IX)"
          "DC (new_var cs True True a tc sd H IX)" "solver_wf (new_var cs True True a tc sd H IX)"
        | (dead) "r = Result 0" "Dead t p"
        using P dc nb by (auto simp: Let_def)
      then show ?thesis
      proof cases
        case (ok a tc sd H IX)
        let ?c = "new_var cs True True a tc sd H IX"
        have api': "API F0 ?c" by (rule new_var_API[OF Cons.prems(2) ok(6,4,5)])
        have ad': "alldec ?c" by (rule new_var_alldec[OF Cons.prems(3) dl])
        have IH: "new_vars p qs ∙ t ⦃λr u. cstep t p ?Z u ∧
            ((r = Result 1 ∧ (∃c'. solver_rep u p c' ∧ API F0 c' ∧ alldec c' ∧ nv c' = nv ?c + length qs)) ∨
             (r = Result 0 ∧ Dead u p))⦄"
          by (rule Cons.IH[OF ok(2) api' ad' _ ro' _ xz']) (use Cons.prems(4,6) ok(3) in simp_all)
        show ?thesis
          using ok(1)
          apply simp
          apply (rule runs_to_weaken[OF IH])
          using cstep_trans_mono[OF c1, where Y="?Z"] ok(3) by auto
      next
        case dead
        then show ?thesis using c1 by simp
      qed
    qed
    done
qed

section ‹Adding the clauses›

text ‹Clause ‹i› is a caller-owned ‹MsIntVec› holding the C literal codes
  of ‹Cs ! i› (CNF.thy: ‹lit_var l = l div 2›, ‹lit_sign l = odd l›, negative
  literal = odd code; DIMACS ‹d› ↦ ‹2 (|d| - 1) + (if d < 0 then 1 else 0)›),
  with its own ‹bool accepted› cell.  The client continues after
  ‹*accepted = false› (as the DIMACS parser does; later calls are no-ops,
  ‹inp_add.not_ok›, and solve answers FALSE) and stops on a 0 return.›
primrec add_clauses :: "MsSolver_C ptr ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "add_clauses p [] = return 1"
| "add_clauses p (x # xs) = do { r ← ms_solver_add_clause' p (fst x) (snd x); if r = 0 then return 0 else add_clauses p xs }"

definition pc :: "lifted_globals ⇒ MsIntVec_C ptr × 8 word ptr ⇒ addr set" where
  "pc s x = int.fp s (fst x) ∪ ptr_span (snd x)"

definition pok :: "lifted_globals ⇒ MsIntVec_C ptr × 8 word ptr ⇒ int list ⇒ bool" where
  "pok s x C ⟷ irep s (fst x) C ∧ IS_VALID(8 word) s (snd x) ∧ int.fp s (fst x) ∩ ptr_span (snd x) = {}"

lemma pieces_frame:
  assumes "lframe A s t" "A ∩ ⋃ (pc s ` set xs) = {}" "list_all2 (pok s) xs Cs"
  shows "list_all2 (pok t) xs Cs ∧ map (pc t) xs = map (pc s) xs"
  using assms
proof (induction xs arbitrary: Cs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain C Cs' where Cs: "Cs = C # Cs'" and px: "pok s x C" and r: "list_all2 (pok s) xs Cs'"
    using Cons.prems(3) by (cases Cs) auto
  have dx: "A ∩ int.fp s (fst x) = {}" "ptr_span (snd x) ∩ A = {}" using Cons.prems(2) by (auto simp: pc_def)
  have i: "irep t (fst x) C ∧ int.fp t (fst x) = int.fp s (fst x)"
    using irep_frame px Cons.prems(1) dx(1) by (blast dest: irep_frame[of s "fst x" C A t] intro: pok_def[THEN iffD1, THEN conjunct1])
  have v: "IS_VALID(8 word) t (snd x)" using lframe_valid[OF Cons.prems(1) dx(2)] px by (simp add: pok_def)
  have IH: "list_all2 (pok t) xs Cs' ∧ map (pc t) xs = map (pc s) xs"
    by (rule Cons.IH[OF Cons.prems(1) _ r]) (use Cons.prems(2) in auto)
  have hx: "pok t x C" using i v px by (simp add: pok_def)
  have hpc: "pc t x = pc s x" using i by (simp add: pc_def)
  show ?case using hx hpc IH Cs by simp
qed

lemma add_clauses_spec:
  assumes "solver_rep s p cs" "API F0 cs" "alldec cs" "list_all2 (pok s) xs Cs"
    "∀C∈set Cs. ∀l∈set C. lit_var l < nv cs" "pdisj (map (pc s) xs)" "xloc s p (⋃ (pc s ` set xs))"
  shows "add_clauses p xs ∙ s ⦃λr t. cstep s p (⋃ (pc s ` set xs)) t ∧
     ((r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ API (F0 @ Cs) c' ∧ alldec c' ∧ nv c' = nv cs)) ∨
      (r = Result 0 ∧ Dead t p))⦄"
  using assms
proof (induction xs arbitrary: s cs F0 Cs)
  case Nil
  then show ?case by simp (runs_to_vcg; auto)
next
  case (Cons x xs)
  obtain C Cs' where Cs: "Cs = C # Cs'" and px: "pok s x C" and r: "list_all2 (pok s) xs Cs'"
    using Cons.prems(4) by (cases Cs) auto
  let ?lp = "fst x" and ?acc = "snd x" and ?Z = "⋃ (pc s ` set xs)"
  have rep: "solver_rep s p cs" and api: "API F0 cs" using Cons.prems by simp_all
  have wf: "solver_wf cs" using api by (simp add: API_def)
  have xl: "xloc s p (pc s x)" "xloc s p ?Z" using Cons.prems(7) by (auto simp: xloc_def)
  have dZ: "pc s x ∩ ?Z = {}" "pdisj (map (pc s) xs)" using Cons.prems(6) by simp_all
  have ir: "irep s ?lp C" and va: "IS_VALID(8 word) s ?acc" and dla: "int.fp s ?lp ∩ ptr_span ?acc = {}"
    using px by (simp_all add: pok_def)
  have ls: "lsep s p ?lp" using xl(1) by (auto simp: lsep_def xloc_def pc_def)
  have jr: "jrep s p ?lp cs C" using rep ir ls by (simp add: jrep_def)
  have xa: "xsep s p ?lp (ptr_span ?acc)" using xl(1) dla by (auto simp: xsep_def xloc_def pc_def afp_def)
  have dv: "∀l∈set C. dec cs ! lit_var l = 1" using Cons.prems(3,5) Cs by (auto simp: alldec_def)
  have xz: "xsep s p ?lp ?Z" using xl(2) dZ(1) by (auto simp: xsep_def xloc_def pc_def afp_def)
  have daz: "ptr_span ?acc ∩ ?Z = {}" using dZ(1) by (auto simp: pc_def)
  note S = ms_solver_add_clause'_API[OF jr api dv xa va]
  show ?case
    unfolding add_clauses.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have st: "astep s p ?lp (ptr_span ?acc) t" using P by simp
      obtain A where xz': "xsep t p ?lp ?Z" and fA: "lframe A s t" and dA: "A ∩ ?Z = {}"
        using astep_keep[OF st xz daz] by blast
      have xz'': "xloc t p ?Z" using xz' by (auto simp: xsep_def xloc_def afp_def)
      note PF = pieces_frame[OF fA dA r]
      have Zeq: "⋃ (pc t ` set xs) = ?Z" using PF arg_cong[OF PF[THEN conjunct2], of set] by simp
      have c1: "cstep s p (⋃ (pc s ` set (x # xs))) t"
        by (rule cstep_mono[OF astep_cstep[OF st]]) (auto simp: pc_def)
      consider (ok) cs' W where "r = Result 1" "jrep t p ?lp cs' W" "inp_add pg_rel cs C cs'" "API (F0 @ [C]) cs'"
        | (dead) "r = Result 0" "Dead t p"
        using P by blast
      then show ?thesis
      proof cases
        case (ok cs' W)
        have rep': "solver_rep t p cs'" using ok(2) by (simp add: jrep_def)
        have wf': "solver_wf cs'" using ok(4) by (simp add: API_def)
        have ad': "alldec cs'" by (rule inp_add_alldec[OF ok(3) wf wf' Cons.prems(3)])
        have nv': "nv cs' = nv cs" using inp_add_nv_dv[OF ok(3)] by simp
        have pdt: "pdisj (map (pc t) xs)" using dZ(2) PF[THEN conjunct2] by (simp only:)
        have IH: "add_clauses p xs ∙ t ⦃λr u. cstep t p (⋃ (pc t ` set xs)) u ∧
            ((r = Result 1 ∧ (∃c'. solver_rep u p c' ∧ API ((F0 @ [C]) @ Cs') c' ∧ alldec c' ∧ nv c' = nv cs')) ∨
             (r = Result 0 ∧ Dead u p))⦄"
          by (rule Cons.IH[OF rep' ok(4) ad' PF[THEN conjunct1]])
             (use Cons.prems(5) Cs nv' pdt xz'' Zeq in ‹simp_all›)
        show ?thesis
          using ok(1)
          apply simp
          apply (rule runs_to_weaken[OF IH])
          using cstep_trans_mono[OF c1, where Y="?Z"] nv' Cs Zeq by auto
      next
        case dead
        then show ?thesis using c1 by simp
      qed
    qed
    done
qed

section ‹Composition›

lemma cstep_keep:
  assumes st: "cstep s p X t" and l: "xloc s p Z" and d: "X ∩ Z = {}"
  shows "xloc t p Z ∧ (∃A. lframe A s t ∧ A ∩ Z = {})"
proof -
  obtain B where b: "sfresh s (sfp s p ∪ X) B" "lframe (sfp s p ∪ X ∪ B) s t" "sfp t p ⊆ sfp s p ∪ X ∪ B"
    using st by (auto simp: cstep_def)
  have dj: "(sfp s p ∪ X ∪ B) ∩ Z = {}" using b(1) l d by (auto simp: sfresh_def xloc_def)
  have ty: "∀x∈Z. heap_typing t x = heap_typing s x" using lframe_typing_out[OF b(2)] dj by blast
  have "xloc t p Z"
    unfolding xloc_def
  proof
    fix x assume x: "x ∈ Z"
    have l1: "x ∉ sfp s p" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xloc_def)
    have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    then show "x ∉ sfp t p ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(3) dj l1 ty x by auto
  qed
  then show ?thesis using b(2) dj by blast
qed

lemma pdisj_append: "pdisj (Xs @ Ys) ⟷ pdisj Xs ∧ pdisj Ys ∧ ⋃ (set Xs) ∩ ⋃ (set Ys) = {}"
  by (induction Xs) auto

text ‹The caller region: output cells of ‹new_var›, clause vectors and
  their ‹accepted› cells, the assumption vector and the result cell.›
definition creg :: "lifted_globals ⇒ 32 signed word ptr list ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒
    MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ addr set" where
  "creg s qs xs av out = ospan qs ∪ ⋃ (pc s ` set xs) ∪ int.fp s av ∪ ptr_span out"

text ‹Frame of the whole run, relative to the state before ‹ms_solver_init›:
  only the solver struct, the caller region ‹R›, and blocks ‹B› that were
  unallocated or free stack at the start change; the solver's footprint
  stays inside these.›
definition cfr :: "lifted_globals ⇒ MsSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "cfr s p R t ≡ ∃B. sfresh s (ptr_span p ∪ R) B ∧ lframe (ptr_span p ∪ R ∪ B) s t ∧ sfp t p ⊆ ptr_span p ∪ R ∪ B"

lemma init_cstep_cfr:
  assumes f0: "lframe (ptr_span p) s t0" and sf: "sfp t0 p = ptr_span p" and c: "cstep t0 p R t"
  shows "cfr s p R t"
proof -
  obtain B where b: "sfresh t0 (sfp t0 p ∪ R) B" "lframe (sfp t0 p ∪ R ∪ B) t0 t" "sfp t p ⊆ sfp t0 p ∪ R ∪ B"
    using c by (auto simp: cstep_def)
  have f: "sfresh s (ptr_span p ∪ R) ({} ∪ B)"
    by (rule sfresh_trans_step[where X="{}" and F'="sfp t0 p ∪ R"]) (use f0 b sf in ‹auto intro: lframe_mono›)
  have l: "lframe (ptr_span p ∪ R ∪ B) s t"
    by (rule lframe_mono[OF lframe_trans[OF f0 b(2)]]) (use sf in blast)
  show ?thesis unfolding cfr_def using f l b(3) sf by auto
qed

lemma solve_stage:
  assumes rep: "solver_rep t2 p c2" and api: "API F0 c2" and av: "irep t2 av A"
    and xl: "xloc t2 p (int.fp t2 av ∪ ptr_span out)" and rvo: "root_ptr_valid (heap_typing t2) out"
    and la: "length A < 2 ^ 30" and H: "search_hyp F0 A p"
  shows "ms_solver_solve_limited' p av out ∙ t2 ⦃λr t. cstep t2 p (int.fp t2 av ∪ ptr_span out) t ∧
     (∀x∈ptr_span out. x ∉ sfp t p) ∧ solveR F0 A p out r t⦄"
proof -
  have sub: "int.fp t2 (ivp p IAssumptions) ⊆ sfp t2 p" using cfp_sfp[of t2 p "CI IAssumptions"] by simp
  have dis: "int.fp t2 av ∩ int.fp t2 (ivp p IAssumptions) = {}" using xl sub by (auto simp: xloc_def)
  have xo: "xloc t2 p (ptr_span out)" using xl by (auto simp: xloc_def)
  have SL: "ms_solver_solve_limited' p av out ∙ t2 ⦃λr t. sstep t2 p (ptr_span out) t ∧ solveR F0 A p out r t⦄"
    by (rule ms_solver_solve_limited'_spec[OF rep api _ irep_rep[OF av] _ dis H xo rvo])
       (use la av in ‹simp_all add: ms_int_max_def irep_def›)
  show ?thesis
    apply (rule runs_to_weaken[OF SL])
    subgoal for r t
      using sstep_out_sfp[of t2 p "ptr_span out" t] xo cstep_mono[OF sstep_cstep, of t2 p "ptr_span out" t]
      by (auto simp: sloc_def xloc_def)
    done
qed

lemma add_solve_stage:
  assumes rep: "solver_rep t1 p c1" and api: "API [] c1" and ad: "alldec c1" and cl: "list_all2 (pok t1) xs Cs"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < nv c1"
    and pd: "pdisj (map (pc t1) xs @ [int.fp t1 av, ptr_span out])"
    and xl: "xloc t1 p (⋃ (pc t1 ` set xs) ∪ (int.fp t1 av ∪ ptr_span out))"
    and av: "irep t1 av A" and rvo: "root_ptr_valid (heap_typing t1) out"
    and la: "length A < 2 ^ 30" and H: "search_hyp Cs A p"
  shows "(do { r ← add_clauses p xs; if r = 0 then return 0 else ms_solver_solve_limited' p av out }) ∙ t1
     ⦃λr t. cstep t1 p (⋃ (pc t1 ` set xs) ∪ (int.fp t1 av ∪ ptr_span out)) t ∧
            (∀x∈ptr_span out. x ∉ sfp t p) ∧ solveR Cs A p out r t⦄"
proof -
  let ?V = "⋃ (pc t1 ` set xs)" and ?W = "int.fp t1 av ∪ ptr_span out"
  have pdV: "pdisj (map (pc t1) xs)" and dVW: "?V ∩ ?W = {}" using pd by (auto simp: pdisj_append)
  have xlV: "xloc t1 p ?V" and xlW: "xloc t1 p ?W" using xl by (auto simp: xloc_def)
  note S = add_clauses_spec[OF rep api ad cl rng pdV xlV]
  show ?thesis
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF S])
    subgoal premises P for r t
    proof -
      have cs: "cstep t1 p ?V t" using P by simp
      obtain A' where xW: "xloc t p ?W" and fA: "lframe A' t1 t" and dA: "A' ∩ ?W = {}"
        using cstep_keep[OF cs xlW dVW] by blast
      have av': "irep t av A ∧ int.fp t av = int.fp t1 av" by (rule irep_frame[OF av fA]) (use dA in blast)
      have rvo': "root_ptr_valid (heap_typing t) out"
        by (rule root_ptr_valid_ty[OF rvo]) (use lframe_typing_out[OF fA] dA in blast)
      have xW': "xloc t p (int.fp t av ∪ ptr_span out)" using xW av' by simp
      have c1: "cstep t1 p (?V ∪ ?W) t" by (rule cstep_mono[OF cs]) blast
      consider (ok) c2 where "r = Result 1" "solver_rep t p c2" "API Cs c2"
        | (dead) "r = Result 0" "Dead t p"
        using P by auto
      then show ?thesis
      proof cases
        case (ok c2)
        note S3 = solve_stage[OF ok(2,3) av'[THEN conjunct1] xW' rvo' la H]
        show ?thesis
          using ok(1)
          apply simp
          apply (rule runs_to_weaken[OF S3])
          using cstep_trans_mono[OF c1, where Y="int.fp t av ∪ ptr_span out"] av' by auto
      next
        case dead
        then show ?thesis using c1 xW by (simp add: solveR_def xloc_def)
      qed
    qed
    done
qed

section ‹The client program›

text ‹The client: initialise the caller-allocated solver struct, create one
  variable per output cell, add the clauses, solve under the assumptions
  (vector ‹av›, result cell ‹out›); a 0 return of any call ends the run with
  0.  Release follows in ‹client› below.›
definition client_solve :: "MsSolver_C ptr ⇒ 32 signed word ptr list ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒
    MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "client_solve p qs xs av out = do {
     ms_solver_init' p;
     r ← new_vars p qs;
     if r = 0 then return 0 else do {
       r ← add_clauses p xs;
       if r = 0 then return 0 else ms_solver_solve_limited' p av out } }"

definition client :: "MsSolver_C ptr ⇒ 32 signed word ptr list ⇒ (MsIntVec_C ptr × 8 word ptr) list ⇒
    MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad" where
  "client p qs xs av out = do { r ← client_solve p qs xs av out; ms_solver_release' p; return r }"

theorem client_solve_spec:
  assumes v: "IS_VALID(MsSolver_C) s p"
    and ro: "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)"
    and cl: "list_all2 (pok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span p # map (λq. ptr_span (outp q)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < length qs"
    and la: "length A < 2 ^ 30"
    and H: "search_hyp Cs A p"
  shows "client_solve p qs xs av out ∙ s ⦃λr t. cfr s p (creg s qs xs av out) t ∧
           (∀x∈ptr_span out. x ∉ sfp t p) ∧ solveR Cs A p out r t⦄"
proof -
  let ?Q = "ospan qs" and ?V = "⋃ (pc s ` set xs)" and ?W = "int.fp s av ∪ ptr_span out"
  let ?R = "creg s qs xs av out"
  have R: "?R = ?Q ∪ (?V ∪ ?W)" by (auto simp: creg_def)
  have dp: "ptr_span p ∩ ?R = {}" using dj by (auto simp: R pdisj_append)
  have pdQ: "pdisj (map (λq. ptr_span (outp q)) qs)" and dQ: "?Q ∩ (?V ∪ ?W) = {}"
    and pdVW: "pdisj (map (pc s) xs @ [int.fp s av, ptr_span out])"
    using dj by (auto simp: pdisj_append)
  show ?thesis
    unfolding client_solve_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ms_solver_init'_spec[OF v]])
    subgoal premises P0 for r0 t0
    proof -
      have rep0: "solver_rep t0 p cs_init" and sf0: "sfp t0 p = ptr_span p" and f0: "lframe (ptr_span p) s t0"
        using P0 by simp_all
      have ty0: "∀x∈?R. heap_typing t0 x = heap_typing s x" using lframe_typing_out[OF f0] dp by blast
      have xl0: "xloc t0 p ?R"
        unfolding xloc_def
      proof
        fix x assume x: "x ∈ ?R"
        have "x ∉ stack_free (heap_typing t0)"
          using loc x stack_free_pt[of x "heap_typing t0" "heap_typing s"] ty0 by auto
        then show "x ∉ sfp t0 p ∧ fst (heap_typing t0 x) ∧ x ∉ stack_free (heap_typing t0)"
          using sf0 dp loc ty0 x by auto
      qed
      have xlQ: "xloc t0 p ?Q" and xlVW: "xloc t0 p (?V ∪ ?W)" using xl0 R by (auto simp: xloc_def)
      have ro0: "∀q∈set qs. root_ptr_valid (heap_typing t0) (outp q)"
      proof
        fix q assume q: "q ∈ set qs"
        show "root_ptr_valid (heap_typing t0) (outp q)"
          by (rule root_ptr_valid_ty[OF ro[rule_format, OF q]]) (use ty0 q R in blast)
      qed
      have PF0': "list_all2 (pok t0) xs Cs ∧ map (pc t0) xs = map (pc s) xs"
        by (rule pieces_frame[OF f0 _ cl]) (use dp R in blast)
      have av0: "irep t0 av A ∧ int.fp t0 av = int.fp s av" by (rule irep_frame[OF av f0]) (use dp R in blast)
      have rvo0: "root_ptr_valid (heap_typing t0) out" by (rule root_ptr_valid_ty[OF rvo]) (use ty0 R in blast)
      have S1: "new_vars p qs ∙ t0 ⦃λr t. cstep t0 p ?Q t ∧
          ((r = Result 1 ∧ (∃c'. solver_rep t p c' ∧ API [] c' ∧ alldec c' ∧ nv c' = nv cs_init + length qs)) ∨
           (r = Result 0 ∧ Dead t p))⦄"
        by (rule new_vars_spec[OF rep0 cs_init_API alldec_init _ ro0 pdQ xlQ]) (use nb in ‹simp add: cs_init_def›)
      show ?thesis
        apply (intro conjI allI impI)
        subgoal
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF S1])
          subgoal premises P1 for r1 t1
          proof -
            have cs1: "cstep t0 p ?Q t1" using P1 by simp
            obtain A1 where xl1: "xloc t1 p (?V ∪ ?W)" and fA1: "lframe A1 t0 t1" and dA1: "A1 ∩ (?V ∪ ?W) = {}"
              using cstep_keep[OF cs1 xlVW dQ] by blast
            have im0: "pc t0 ` set xs = pc s ` set xs" using arg_cong[OF PF0'[THEN conjunct2], of set] by simp
            have PF1: "list_all2 (pok t1) xs Cs ∧ map (pc t1) xs = map (pc t0) xs"
              by (rule pieces_frame[OF fA1 _ PF0'[THEN conjunct1]]) (unfold im0, use dA1 in blast)
            have im1: "pc t1 ` set xs = pc s ` set xs" using arg_cong[OF PF1[THEN conjunct2], of set] im0 by simp
            have mp1: "map (pc t1) xs = map (pc s) xs" using PF1 PF0' by simp
            have av1: "irep t1 av A ∧ int.fp t1 av = int.fp t0 av"
              by (rule irep_frame[OF av0[THEN conjunct1] fA1]) (use dA1 av0 in blast)
            have rvo1: "root_ptr_valid (heap_typing t1) out"
              by (rule root_ptr_valid_ty[OF rvo0]) (use lframe_typing_out[OF fA1] dA1 in blast)
            have c01: "cstep t0 p ?R t1" by (rule cstep_mono[OF cs1]) (simp add: R)
            consider (ok) c1 where "r1 = Result 1" "solver_rep t1 p c1" "API [] c1" "alldec c1" "nv c1 = length qs"
              | (dead) "r1 = Result 0" "Dead t1 p"
              using P1 by (auto simp: cs_init_def)
            then show ?thesis
            proof cases
              case (ok c1)
              have S2: "(do { r ← add_clauses p xs; if r = 0 then return 0 else ms_solver_solve_limited' p av out }) ∙ t1
                  ⦃λr t. cstep t1 p (⋃ (pc t1 ` set xs) ∪ (int.fp t1 av ∪ ptr_span out)) t ∧
                         (∀x∈ptr_span out. x ∉ sfp t p) ∧ solveR Cs A p out r t⦄"
                apply (rule add_solve_stage[OF ok(2,3,4) PF1[THEN conjunct1] _ _ _ av1[THEN conjunct1] rvo1 la H])
                subgoal using rng ok(5) by simp
                subgoal by (simp only: mp1 av1[THEN conjunct2] av0[THEN conjunct2] pdVW)
                subgoal using xl1 im1 av1 av0 by simp
                done
              show ?thesis
                using ok(1)
                apply simp
                apply (rule runs_to_weaken[OF S2])
                subgoal premises P2 for r t
                proof -
                  have "cstep t1 p ?R t" by (rule cstep_mono[OF P2(2)[THEN conjunct1]]) (use im1 av1 av0 in ‹auto simp: R›)
                  then have "cfr s p ?R t" by (rule init_cstep_cfr[OF f0 sf0 cstep_trans[OF c01]])
                  then show ?thesis using P2 by simp
                qed
                done
            next
              case dead
              have "cfr s p ?R t1" by (rule init_cstep_cfr[OF f0 sf0 c01])
              then show ?thesis using dead xl1 by (simp add: solveR_def xloc_def)
            qed
          qed
          done
        apply (simp_all add: default_unit_def unit_eq)
        done
    qed
    done
qed

(* ---------------------------------------------------------------------
   HYPOTHESES of client_solve_sound / client_safe_and_sound (and of the
   _full versions in Top2.thy, which drop H11):
   H1  v    IS_VALID(MsSolver_C) s p: the caller-allocated solver struct.
   H2  ro   every output cell vars[i] of ms_solver_new_var is a valid root
            int cell (one cell per call; length qs = n variables).
   H3  cl   clause i is a caller-owned MsIntVec (fst (xs!i)) holding the C
            int literal codes of Cs!i (irep: int.rep + values in int range)
            and its own bool accepted cell (snd (xs!i)), disjoint from it.
            Literal code l: variable l div 2, negative iff l odd (CNF.thy).
   H4  av   the assumption vector holds A (irep).
   H5  rvo  the result cell is a valid root MsLbool cell.
   H6  dj   solver struct, output cells, clause pieces, assumption-vector
            footprint and result cell are pairwise disjoint.
   H7  loc  the caller region is allocated and not free stack.
   H8  nb   n < (INT_MAX - 1) div 2 (W0 bound, erratum E1).
   H9  rng  every literal has lit_var l < n (a negative code makes
            ms_solver_add_clause fail, giving result 0).
   H10 la   |A| < 2^30 (finding S3: decision level < INT_MAX - 1).
   H11 H    search_hyp Cs A p (Solve.thy), discharged in Top2.thy by
            Search3's search_hyp_holds / conf_fail_hyp_holds.
   No hypothesis on hooks: ms_solver_init sets interrupt and collect hooks
   to NULL (cs_init) and the client never changes them.

   TRUSTED BASE (semantic, not theorem hypotheses):
   - Isabelle/HOL kernel; AutoCorres2 C parser (Simpl) of core.c with the
     stub headers/preprocessing recorded in isabelle/provenance.json; the
     AutoCorres2 abstraction is proof-producing (Core_Abs.thy).
   - Allocator contract: the 12 allocation wrappers get definitional bodies
     through realloc_rel/free_rel over the ghost allocation table
     (Core_Abs.thy; any fresh block or NULL, free untypes the block).
   - Float unit: the 19 float functions are opaque (C parser MODIFIES
     annotations: arbitrary results, memory frame only); outside the
     verified boundary.
   - External functions: 7 report functions (definitional bodies),
     interrupt hook = any bool, collect hook = guard False (never reached:
     hook NULL).
   - Memory model / ABI: the AutoCorres2 byte heap with heap typing for
     L4V_ARCH=ARM64, and the compiler's agreement with it.
   - The client is a HOL composition of the abstracted entry points (the
     AutoCorres2 image of the corresponding C call sequence), not parsed C.
   - Not covered here: C++ to C correspondence; the simp solver.
   --------------------------------------------------------------------- *)

text ‹What a normal (non-error) result means, stated on the state before
  release: ‹*out› holds the encoded status; TRUE: the solver's model vector
  (heap contents of ‹solver->model›) satisfies every input clause and every
  assumption under any completion of its unassigned (value 2) entries;
  FALSE: no assignment satisfies the clauses together with the assumptions.›
definition sound_result :: "formula ⇒ lit list ⇒ MsSolver_C ptr ⇒ MsLbool_C ptr ⇒ lifted_globals ⇒ bool" where
  "sound_result F0 A p out t ⟷ (∃c res. solver_rep t p c ∧ API F0 c ∧ heap_MsLbool_C t out = sres_enc res ∧
     (res = SR_True ⟶ irep t (ivp p IModel) (model c) ∧ length (model c) = nv c ∧
        (∀σ. (∀v<nv c. model c ! v ≠ 2 ⟶ σ v = (model c ! v = 0)) ⟶
             models σ F0 ∧ (∀a∈set A. lit_true σ a)) ∧ sat_under F0 A) ∧
     (res = SR_False ⟶ ¬ sat_under F0 A))"

lemma solve_post_sound:
  assumes rep: "solver_rep t p c" and sp: "solve_post F0 A res c" and o: "heap_MsLbool_C t out = sres_enc res"
  shows "sound_result F0 A p out t"
proof -
  have M: "res = SR_True ⟹ ∀σ. (∀v<nv c. model c ! v ≠ 2 ⟶ σ v = (model c ! v = 0)) ⟶
             models σ F0 ∧ (∀a∈set A. lit_true σ a)" using sp by (simp add: solve_post_def)
  have S: "res = SR_True ⟹ sat_under F0 A"
    using M[THEN spec[of _ "λv. model c ! v = 0"]] by (auto simp: sat_under_def)
  have F: "res = SR_False ⟹ ¬ sat_under F0 A" using sp unsat_not_sat_under by (auto simp: solve_post_def)
  show ?thesis unfolding sound_result_def
    using rep sp o M S F solver_rep_ivec[OF rep, of IModel] by (auto simp: solve_post_def)
qed

text ‹Main theorem, before release.  Total ‹runs_to›: every guard of the
  composed AutoCorres2 program holds (memory safety in the AutoCorres2/Simpl
  semantics: no invalid pointer access, no undefined arithmetic) and the run
  terminates.  Result 0: an allocation/error state (‹Dead›: solver marked
  failed, still released-only); no SAT/UNSAT claim.  Result 1: ‹sound_result›.›
theorem client_solve_sound:
  assumes v: "IS_VALID(MsSolver_C) s p"
    and ro: "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)"
    and cl: "list_all2 (pok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span p # map (λq. ptr_span (outp q)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < length qs"
    and la: "length A < 2 ^ 30"
    and H: "search_hyp Cs A p"
  shows "client_solve p qs xs av out ∙ s ⦃λr t. cfr s p (creg s qs xs av out) t ∧
           (∀x∈ptr_span out. x ∉ sfp t p) ∧ (∃c. solver_rep t p c) ∧
           ((r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ sound_result Cs A p out t))⦄"
  apply (rule runs_to_weaken[OF client_solve_spec[OF v ro cl av rvo dj loc nb rng la H]])
  apply (clarsimp simp: solveR_def)
  apply (auto simp: Dead_def intro: solve_post_sound)
  done

text ‹The whole client including ‹ms_solver_release›.  Besides the result
  claims (the status cell is caller-owned and survives release), the run
  only changed the solver struct, the caller region and blocks that were
  unallocated or free stack at the start; every block the solver owned
  before release is deallocated (untyped) afterwards; the struct is valid
  and marked failed.›
theorem client_safe_and_sound:
  assumes v: "IS_VALID(MsSolver_C) s p"
    and ro: "∀q∈set qs. root_ptr_valid (heap_typing s) (outp q)"
    and cl: "list_all2 (pok s) xs Cs"
    and av: "irep s av A"
    and rvo: "root_ptr_valid (heap_typing s) out"
    and dj: "pdisj (ptr_span p # map (λq. ptr_span (outp q)) qs @ map (pc s) xs @ [int.fp s av, ptr_span out])"
    and loc: "∀x∈creg s qs xs av out. fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    and nb: "length qs < (ms_int_max - 1) div 2"
    and rng: "∀C∈set Cs. ∀l∈set C. lit_var l < length qs"
    and la: "length A < 2 ^ 30"
    and H: "search_hyp Cs A p"
  shows "client p qs xs av out ∙ s ⦃λr u.
     (∃B. sfresh s (ptr_span p ∪ creg s qs xs av out) B ∧ lframe (ptr_span p ∪ creg s qs xs av out ∪ B) s u) ∧
     IS_VALID(MsSolver_C) u p ∧ MsSolver_C.failed_C (heap_MsSolver_C u p) = 1 ∧
     (r = Result 0 ∨ r = Result 1) ∧
     (r = Result 1 ⟶ (∃res. heap_MsLbool_C u out = sres_enc res ∧
        (res = SR_True ⟶ sat_under Cs A) ∧ (res = SR_False ⟶ ¬ sat_under Cs A))) ∧
     (∃t. cfr s p (creg s qs xs av out) t ∧ (r = Result 1 ⟶ sound_result Cs A p out t) ∧ (r = Result 0 ⟶ Dead t p) ∧
          lframe (sfp t p) t u ∧ (∀x∈sfp t p - ptr_span p. ¬ fst (heap_typing u x)))⦄"
  unfolding client_def
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF client_solve_sound[OF v ro cl av rvo dj loc nb rng la H]])
  subgoal premises P for r t
  proof -
    obtain c where rep: "solver_rep t p c" using P by blast
    have cf: "cfr s p (creg s qs xs av out) t" and xo: "∀x∈ptr_span out. x ∉ sfp t p"
      and R: "(r = Result 0 ∧ Dead t p) ∨ (r = Result 1 ∧ sound_result Cs A p out t)" using P by simp_all
    show ?thesis
      apply (intro conjI allI impI)
      subgoal for w
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF ms_solver_release'_spec[OF rep]])
        subgoal premises Q for r' u
        proof -
          have fr: "lframe (sfp t p) t u" using Q by simp
          obtain B where b: "sfresh s (ptr_span p ∪ creg s qs xs av out) B"
              "lframe (ptr_span p ∪ creg s qs xs av out ∪ B) s t" "sfp t p ⊆ ptr_span p ∪ creg s qs xs av out ∪ B"
            using cf by (auto simp: cfr_def)
          have F: "lframe (ptr_span p ∪ creg s qs xs av out ∪ B) s u"
            by (rule lframe_mono[OF lframe_trans[OF b(2) fr]]) (use b(3) in blast)
          have ov: "heap_MsLbool_C u out = heap_MsLbool_C t out"
          proof -
            have "ptr_span out ∩ sfp t p = {}" using xo by blast
            then show ?thesis using fr by (simp add: lframe_def heaps_agree_def)
          qed
          have SR: "r = Result 1 ⟹ ∃res. heap_MsLbool_C u out = sres_enc res ∧
               (res = SR_True ⟶ sat_under Cs A) ∧ (res = SR_False ⟶ ¬ sat_under Cs A)"
            using R ov by (auto simp: sound_result_def)
          show ?thesis
            apply (intro conjI allI impI)
            subgoal for w'
              apply simp
              apply runs_to_vcg
              using F b(1) Q R SR fr cf P by auto
            apply (simp_all add: default_unit_def unit_eq)
            done
        qed
        done
      apply (simp_all add: default_unit_def unit_eq)
      done
  qed
  done

end
