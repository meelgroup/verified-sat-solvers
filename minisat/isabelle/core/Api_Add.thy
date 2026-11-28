(* SIMP_PLAN WP7 (add wrappers): total C-level specifications of the add
   wrappers of c/minisat_api.c after C change A13 (commit bcef807).

   The wrappers fill the solver's add_tmp vector and call the static helpers
   api_solver_add_tmp / api_simp_add_tmp, which copy add_tmp into a
   stack-local MsIntVec ‹clause›, add that copy with ms_solver_add_clause /
   ms_simp_add_clause (so the caller vector of the add is separated from the
   solver: Input2's ‹lsep›, the simplifier's ‹¬ rcheck› spec), copy the
   resulting clause back into add_tmp and release the local on every path.

   Core solver: api_solver_add_tmp'_spec refines the client step of
   Top.add_clauses_spec (Input2.ms_solver_add_clause'_API): a client step
   ‹cstep› writing only ‹*out›; on a normal return API and alldec hold for
   F0 @ [C], nv is kept and ‹*out› is ok; otherwise the solver is Dead.
   add_tmp is not part of API/AINV (API_addtmp), so the copy back only changes
   the add_tmp component of the abstract state.  The wrappers' posts are the
   same relation for C the literals put into add_tmp. *)
theory Api_Add
  imports Simp_Elim2 Simp_Elim_Frames "MiniSat_AC2.Top"
begin

section ‹Core solver: the stack-local copy of ‹add_tmp››

lemma lframe_w8_out: "lframe A s t ⟹ ptr_span c ∩ A = {} ⟹ heap_w8 t c = heap_w8 s c"
  by (simp add: lframe_def heaps_agree_def)

text ‹‹xsep› of a caller cell whose typing a joint step keeps.›
lemma xsep_keep_ty:
  assumes st: "astep s p lvp Y t" and l: "xsep s p lvp X" and ty: "∀x∈X. heap_typing t x = heap_typing s x"
  shows "xsep t p lvp X"
proof -
  obtain B where b: "sfresh s (afp s p lvp) B" "afp t p lvp ⊆ afp s p lvp ∪ B"
    using st by (auto simp: astep_def)
  show ?thesis
    unfolding xsep_def
  proof
    fix x assume x: "x ∈ X"
    have l1: "x ∉ afp s p lvp" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using l x by (auto simp: xsep_def)
    have "x ∉ B" using b(1) l1 by (auto simp: sfresh_def)
    moreover have "x ∉ stack_free (heap_typing t)"
      using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] ty x by auto
    ultimately show "x ∉ afp t p lvp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
      using b(2) l1 ty x by auto
  qed
qed

text ‹Invariant inside the stack frame of the local ‹clause› (‹vp›) of
  ‹api_solver_add_tmp›: ‹s0› is the state right after ‹ms_vec_init›, ‹out›
  the caller's ‹bool› cell with current value ‹cv›.›
definition cinv :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ 8 word ptr ⇒ cst ⇒ int list ⇒ 8 word ⇒
    lifted_globals ⇒ bool" where
  "cinv s0 p vp out cs W cv t ≡ solver_rep t p cs ∧ irep t vp W ∧ lsep t p vp ∧ astep s0 p vp (ptr_span out) t ∧
     tyeq (ptr_span vp) s0 t ∧ xsep t p vp (ptr_span out) ∧ root_ptr_valid (heap_typing t) out ∧ heap_w8 t out = cv"

lemma cinv_step:
  assumes I: "cinv s0 p vp out cs W cv u" and st: "astep u p vp {} t"
    and rep: "solver_rep t p cs'" and ir: "irep t vp W'" and ls: "lsep t p vp"
  shows "cinv s0 p vp out cs' W' cv t"
proof -
  have a0: "astep s0 p vp (ptr_span out) u" and te: "tyeq (ptr_span vp) s0 u" and xs: "xsep u p vp (ptr_span out)"
    and rv: "root_ptr_valid (heap_typing u) out" and cv: "heap_w8 u out = cv" using I by (simp_all add: cinv_def)
  obtain A where xt: "xsep t p vp (ptr_span out)" and fA: "lframe A u t" and dA: "A ∩ ptr_span out = {}"
    using astep_keep[OF st xs] by blast
  have a1: "astep s0 p vp (ptr_span out) t" by (rule astep_trans_x[OF a0 st _ xs]) simp
  have tv: "∀x∈ptr_span vp. heap_typing t x = heap_typing u x" using st by (simp add: astep_def)
  have te1: "tyeq (ptr_span vp) s0 t" using te tv by (simp add: tyeq_def)
  have tyo: "∀x∈ptr_span out. heap_typing t x = heap_typing u x" using lframe_typing_out[OF fA] dA by blast
  have rv1: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rv]) (use tyo in simp)
  have cv1: "heap_w8 t out = cv" using lframe_w8_out[OF fA] dA cv by (simp add: Int_commute)
  show ?thesis unfolding cinv_def using rep ir ls a1 te1 xt rv1 cv1 by simp
qed

text ‹‹ms_vec_copy(&s->add_tmp, &clause)›.›
lemma c_copy_in:
  assumes I: "cinv s0 p vp out cs W cv u"
  shows "ms_vec_copy' (ivp p IAddTmp) vp ∙ u ⦃λr t.
     (r = Result 1 ∧ cinv s0 p vp out cs (iget IAddTmp cs) cv t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  have rep: "solver_rep u p cs" and il: "irep u vp W" and ls: "lsep u p vp" using I by (simp_all add: cinv_def)
  let ?a = "ivp p IAddTmp"
  have ra: "int.rep u ?a (map word_of_int (iget IAddTmp cs))" and ia: "irange (iget IAddTmp cs)"
    using solver_rep_ivec_rep[OF rep, of IAddTmp] by simp_all
  have fa: "int.fp u ?a ⊆ sfp u p" using cfp_sfp[of u p "CI IAddTmp"] by simp
  have dl: "int.fp u vp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
  have dis: "int.fp u ?a ∩ int.fp u vp = {}" using fa dl by blast
  have ne: "?a ≠ vp" using dis ptr_span_self[of vp] by (auto simp: int.fp_def)
  have X: "∀x∈ptr_span vp. fst (heap_typing u x)" using int.rep_typed[OF irep_rep[OF il]] by (auto simp: int.fp_def)
  have dX: "ptr_span vp ∩ int.blk u vp = {}" by (rule int.rep_disj[OF irep_rep[OF il]])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_ty[OF irep_rep[OF il] X dX, of ?a]
             ms_vec_copy'_spec[OF ra irep_rep[OF il] dis]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 r t)
    show ?case
    proof (cases "r = Result 1")
      case False then show ?thesis using 1 ne by auto
    next
      case True
      then have rt: "int.rep t vp (map word_of_int (iget IAddTmp cs))" and fr: "lframe (int.fp u vp ∪ int.blk t vp) u t"
        and fi: "fresh_in u (int.fp u vp) (int.blk t vp)" and te: "tyeq (ptr_span vp) u t" using 1 ne by auto
      have dB: "int.blk t vp ∩ sfp u p = {}"
        using fi dl solver_rep_typed[OF rep] by (fastforce simp: fresh_in_def)
      have dA: "(int.fp u vp ∪ int.blk t vp) ∩ sfp u p = {}" using dl dB by blast
      note R = solver_rep_frame[OF rep fr dA]
      have ir: "irep t vp (iget IAddTmp cs)" using rt ia by (simp add: irep_def)
      have fpt: "int.fp t vp ⊆ int.fp u vp ∪ int.blk t vp" by (auto simp: int.fp_def)
      have lt: "lsep t p vp" using fpt dA R int_blk_not_stack[OF rt] by (auto simp: lsep_def)
      have sf: "sfresh u (afp u p vp) (int.blk t vp)"
        by (rule sfresh_mono[OF fresh_in_sfresh[OF fi]]) (auto simp: afp_def)
      have st: "astep u p vp {} t"
      proof (rule astepI[OF fr _ sf])
        show "int.fp u vp ∪ int.blk t vp ⊆ afp u p vp ∪ int.blk t vp ∪ {}" by (auto simp: afp_def)
        show "afp t p vp ⊆ afp u p vp ∪ int.blk t vp" using R fpt by (auto simp: afp_def)
        show "∀x∈ptr_span vp. heap_typing t x = heap_typing u x" using te by (simp add: tyeq_def)
        show "lvok t p vp" using ir lt by (auto simp: lvok_def)
      qed
      show ?thesis using True cinv_step[OF I st conjunct1[OF R] ir lt] by simp
    qed
  qed
qed

text ‹‹ms_vec_copy(&clause, &s->add_tmp)› (the copy back).›
lemma c_copy_back:
  assumes I: "cinv s0 p vp out cs W cv u"
  shows "ms_vec_copy' vp (ivp p IAddTmp) ∙ u ⦃λr t.
     (r = Result 1 ∧ cinv s0 p vp out (iupd IAddTmp (λ_. W) cs) W cv t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  have rep: "solver_rep u p cs" and il: "irep u vp W" and ls: "lsep u p vp" using I by (simp_all add: cinv_def)
  let ?a = "ivp p IAddTmp"
  have ra: "int.rep u ?a (map word_of_int (iget IAddTmp cs))"
    using solver_rep_ivec_rep[OF rep, of IAddTmp] by simp_all
  have fa: "int.fp u ?a ⊆ sfp u p" using cfp_sfp[of u p "CI IAddTmp"] by simp
  have dl: "int.fp u vp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
  have dis: "int.fp u vp ∩ int.fp u ?a = {}" using fa dl by blast
  have ne: "vp ≠ ?a" using dis ptr_span_self[of vp] unfolding int.fp_def by blast
  have iw: "irange W" using il by (simp add: irep_def)
  have dj: "ptr_span p ∩ int.blk u ?a = {}"
    by (rule solver_rep_ivec_dj[OF rep])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sd[OF ra solver_rep_valid[OF rep] dj, of vp]
              ms_vec_copy'_spec[OF irep_rep[OF il] ra dis]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 r t)
    show ?case
    proof (cases "r = Result 1")
      case False then show ?thesis using 1 ne by auto
    next
      case True
      then have na: "int.rep t ?a (map word_of_int W)" and rt: "int.rep t vp (map word_of_int W)"
        and fe: "int.fp t vp = int.fp u vp" and fr: "lframe (int.fp u ?a ∪ int.blk t ?a) u t"
        and fi: "fresh_in u (int.fp u ?a) (int.blk t ?a)" and de: "sd_eq p u t" using 1 ne by auto
      have sf: "sfresh u (int.fp u ?a) (int.blk t ?a)" by (rule fresh_in_sfresh[OF fi])
      have new: "irep t ?a W" using na iw by (simp add: irep_def)
      have k: "solver_rep t p (iupd IAddTmp (λ_. W) cs) ∧ sfp t p ⊆ sfp u p ∪ int.blk t ?a"
        by (rule solver_rep_upd_ivec[where X = "{}", OF rep fr _ sf _ new _ sd_eq_sded[OF de]]) simp_all
      have ss: "sstep u p {} t"
        by (rule sstepI[OF fr _ sfresh_mono[OF sf fa subset_refl]]) (use fa k in auto)
      have dY: "{} ∩ int.fp u vp = {}" by simp
      note SA = sstep_astep[OF rep il ls ss dY]
      show ?thesis using True cinv_step[OF I SA[THEN conjunct2, THEN conjunct2, THEN conjunct2] conjunct1[OF k]
          SA[THEN conjunct1] SA[THEN conjunct2, THEN conjunct2, THEN conjunct1]] by simp
    qed
  qed
qed

text ‹‹ms_vec_clear(&clause, true)›.›
lemma c_clear:
  assumes I: "cinv s0 p vp out cs W cv u"
  shows "ms_vec_clear' vp 1 ∙ u ⦃λr t. cinv s0 p vp out cs [] cv t⦄"
proof -
  have rep: "solver_rep u p cs" and il: "irep u vp W" and ls: "lsep u p vp" using I by (simp_all add: cinv_def)
  have rp: "int.rep u vp (map word_of_int W)" by (rule irep_rep[OF il])
  have dX: "ptr_span vp ∩ int.blk u vp = {}" by (rule int.rep_disj[OF rp])
  have dl: "int.fp u vp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_clear'_spec_ty[OF rp dX, of 1]], goal_cases)
    case (1 r t)
    have rt: "int.rep t vp []" and bt: "int.blk t vp = {}" and fr: "lframe (int.fp u vp) u t"
      and te: "tyeq (ptr_span vp) u t" using 1 by simp_all
    note R = solver_rep_frame[OF rep fr dl]
    have fpt: "int.fp t vp = ptr_span vp" using bt by (simp add: int.fp_def)
    have ir: "irep t vp []" using rt by (simp add: irep_def irange_def)
    have lt: "lsep t p vp" using fpt dl R int_blk_not_stack[OF rt] by (auto simp: lsep_def int.fp_def)
    have st: "astep u p vp {} t"
    proof (rule astepI[OF fr _ _ _ _ _, where B="{}"])
      show "int.fp u vp ⊆ afp u p vp ∪ {} ∪ {}" by (auto simp: afp_def)
      show "sfresh u (afp u p vp) {}" by (simp add: sfresh_def)
      show "afp t p vp ⊆ afp u p vp ∪ {}" using R fpt by (auto simp: afp_def int.fp_def)
      show "∀x∈ptr_span vp. heap_typing t x = heap_typing u x" using te by (simp add: tyeq_def)
      show "lvok t p vp" using ir lt by (auto simp: lvok_def)
    qed
    show ?case by (rule cinv_step[OF I st conjunct1[OF R] ir lt])
  qed
qed

text ‹‹s->failed = true›.›
lemma c_fail:
  assumes I: "cinv s0 p vp out cs W cv u"
  shows "cinv s0 p vp out (cs⦇failed := True⦈) W cv
           (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u)"
proof -
  let ?t = "heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u"
  have rep: "solver_rep u p cs" and il: "irep u vp W" and ls: "lsep u p vp" using I by (simp_all add: cinv_def)
  have eq: "?t = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C u p)))) u"
    by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) u ?t"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  note w = solver_rep_failed_write[OF rep]
  have dl: "int.fp u vp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
  have ps: "ptr_span p ⊆ sfp u p" by (simp add: sfp_def)
  have dp: "ptr_span p ∩ int.fp u vp = {}" using dl ps by blast
  note IF = irep_frame[OF il fr dp]
  have lt: "lsep ?t p vp" using IF w dl int_blk_not_stack[OF irep_rep[OF conjunct1[OF IF]]] by (auto simp: lsep_def)
  have st: "astep u p vp {} ?t"
  proof (rule astepI[OF fr _ _ _ _ _, where B="{}"])
    show "ptr_span p ⊆ afp u p vp ∪ {} ∪ {}" using ps by (auto simp: afp_def)
    show "sfresh u (afp u p vp) {}" by (simp add: sfresh_def)
    show "afp ?t p vp ⊆ afp u p vp ∪ {}" using IF w by (auto simp: afp_def)
    show "∀x∈ptr_span vp. heap_typing ?t x = heap_typing u x"
      using lframe_typing_out[OF fr] dp by (auto simp: int.fp_def)
    show "lvok ?t p vp" using IF lt by (auto simp: lvok_def)
  qed
  show ?thesis by (rule cinv_step[OF I st conjunct1[OF w] conjunct1[OF IF] lt])
qed


text ‹‹ms_solver_add_clause(s, &clause, out)›: Input2's API corollary, fused
  with the typing of ‹*out› from SAddClause4 (under ‹swf 0 {} {} {}›).›
lemma c_add:
  assumes I: "cinv s0 p vp out cs C cv u" and api: "API F0 cs" and dv: "∀l∈set C. dec cs ! lit_var l = 1"
  shows "ms_solver_add_clause' p vp out ∙ u ⦃λr t. ∃cs' W. cinv s0 p vp out cs' W (heap_w8 t out) t ∧
     ((r = Result 1 ∧ inp_add pg_rel cs C cs' ∧ API (F0 @ [C]) cs' ∧ (heap_w8 t out ≠ 0 ⟷ ok cs') ∧
        (¬ ok cs' ⟶ ¬ satisfiable (F0 @ [C])) ∧ (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [C]) Api cs')) ∨
      (r = Result 0 ∧ failed cs'))⦄"
proof -
  have rep: "solver_rep u p cs" and il: "irep u vp C" and ls: "lsep u p vp" and a0: "astep s0 p vp (ptr_span out) u"
    and te: "tyeq (ptr_span vp) s0 u" and xs: "xsep u p vp (ptr_span out)" and rv: "root_ptr_valid (heap_typing u) out"
    using I by (simp_all add: cinv_def)
  have jr: "jrep u p vp cs C" using rep il ls by (simp add: jrep_def)
  have wf: "solver_wf cs" using api by (simp add: API_def)
  have va: "IS_VALID(8 word) u out" by (rule core.root_ptr_valid_ptr_valid[OF rv])
  note T = runs_to_partial_of_runs_to[OF ms_solver_add_clause'_swf_ty[OF jr solver_wf_swf[OF wf, of 0] xs va]]
  note A = ms_solver_add_clause'_API[OF jr api dv xs va]
  show ?thesis
  proof (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF T A]], goal_cases)
    case (1 r t)
    have st: "astep u p vp (ptr_span out) t" and ty: "∀y∈ptr_span out. heap_typing t y = heap_typing u y"
      using 1 by simp_all
    have xt: "xsep t p vp (ptr_span out)" by (rule xsep_keep_ty[OF st xs ty])
    have a1: "astep s0 p vp (ptr_span out) t" by (rule astep_trans_x[OF a0 st subset_refl xs])
    have tv: "∀x∈ptr_span vp. heap_typing t x = heap_typing u x" using st by (simp add: astep_def)
    have te1: "tyeq (ptr_span vp) s0 t" using te tv by (simp add: tyeq_def)
    have rv1: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF rv]) (use ty in simp)
    have CI: "cinv s0 p vp out c' W (heap_w8 t out) t" if "solver_rep t p c'" "irep t vp W" "lsep t p vp" for c' W
      unfolding cinv_def using that a1 te1 xt rv1 by simp
    have lv: "lvok t p vp" using st il ls by (auto simp: astep_def lvok_def)
    show ?case
    proof (cases "r = Result 1")
      case True
      then obtain cs' W where j: "jrep t p vp cs' W" and P: "inp_add pg_rel cs C cs'" "API (F0 @ [C]) cs'"
          "(heap_w8 t out ≠ 0) = ok cs'" "¬ ok cs' ⟶ ¬ satisfiable (F0 @ [C])"
          "inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [C]) Api cs'"
        using 1 by auto
      have "cinv s0 p vp out cs' W (heap_w8 t out) t" using j CI by (simp add: jrep_def)
      then show ?thesis using True P by blast
    next
      case False
      then have "Dead t p" using 1 by auto
      then obtain c' where c: "solver_rep t p c'" "failed c'" by (auto simp: Dead_def)
      obtain L where l: "irep t vp L" "lsep t p vp" using lv by (auto simp: lvok_def)
      show ?thesis using CI[OF c(1) l] c(2) 1 False by blast
    qed
  qed
qed

lemma c_init:
  assumes rep: "solver_rep s p cs" and al: "(vp, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_vec_init' vp ∙ (heap_MsIntVec_C.stack_ptr_acquire 1 vs vp d s)
           ⦃λr s0. cinv s0 p vp out cs [] (heap_w8 s out) s0 ∧ lframe (ptr_span vp) s s0 ∧
                   root_ptr_valid (heap_typing s0) vp ∧ sfp s0 p = sfp s p ∧ int.fp s0 vp = ptr_span vp⦄"
proof -
  let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs vp d s"
  note f = hb_stack_alloc_facts[OF al] and a = ivec_stack_acquire[OF al, of vs]
  have v1: "IS_VALID(MsIntVec_C) ?s1 vp" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
  have dj: "ptr_span vp ∩ sfp s p = {}" using f(2) solver_rep_stack_disj[OF rep] by blast
  have dvo: "ptr_span out ∩ ptr_span vp = {}" using xo f(2) by (auto simp: xloc_def)
  show ?thesis
  proof (rule runs_to_weaken[OF ms_vec_init'_spec_ty[OF v1]], elim conjE)
    fix r t assume ty: "heap_typing t = heap_typing ?s1" and r0: "int.rep t vp []" and b0: "int.blk t vp = {}"
      and fr: "lframe (ptr_span vp) ?s1 t"
    have L: "lframe (ptr_span vp) s t" using lframe_trans[OF a[THEN conjunct1] fr] by simp
    note R = solver_rep_frame[OF rep L dj]
    have fp: "int.fp t vp = ptr_span vp" using b0 by (simp add: int.fp_def)
    have rv: "root_ptr_valid (heap_typing t) vp" using f(3) ty a by simp
    have ns: "ptr_span vp ∩ stack_free (heap_typing t) = {}" by (rule root_valid_not_stack_free[OF rv]) simp
    have ls: "lsep t p vp" using fp ns R dj by (simp add: lsep_def)
    have ir: "irep t vp []" using r0 by (simp add: irep_def irange_def)
    have tyo: "∀x∈ptr_span out. heap_typing t x = heap_typing s x" using lframe_typing_out[OF L] dvo by blast
    have rvo: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF ro]) (use tyo in simp)
    have xt: "xsep t p vp (ptr_span out)"
      unfolding xsep_def
    proof
      fix x assume x: "x ∈ ptr_span out"
      have l1: "x ∉ sfp s p" "fst (heap_typing s x)" "x ∉ stack_free (heap_typing s)" using xo x by (auto simp: xloc_def)
      have "x ∉ stack_free (heap_typing t)"
        using l1(3) stack_free_pt[of x "heap_typing t" "heap_typing s"] tyo x by auto
      then show "x ∉ afp t p vp ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
        using l1 tyo x R fp dvo by (auto simp: afp_def)
    qed
    have cv: "heap_w8 t out = heap_w8 s out" by (rule lframe_w8_out[OF L dvo])
    show "cinv t p vp out cs [] (heap_w8 s out) t ∧ lframe (ptr_span vp) s t ∧ root_ptr_valid (heap_typing t) vp ∧
          sfp t p = sfp s p ∧ int.fp t vp = ptr_span vp"
      using R ir ls L rv fp xt rvo cv by (simp add: cinv_def tyeq_def)
  qed
qed

lemma c_release:
  assumes I: "cinv s0 p vp out cs W cv u" and al: "(vp, d) ∈ stack_allocs 1 S TYPE(MsIntVec_C) (heap_typing s)"
    and s0fr: "lframe (ptr_span vp) s s0" and rv0: "root_ptr_valid (heap_typing s0) vp"
    and sfp0: "sfp s0 p = sfp s p" and fp0: "int.fp s0 vp = ptr_span vp"
  defines "t ≡ heap_MsIntVec_C.stack_ptr_release 1 vp u"
  shows "root_ptr_valid (heap_typing u) vp ∧ solver_rep t p cs ∧ cstep s p (ptr_span out) t ∧ heap_w8 t out = cv"
proof -
  note f = hb_stack_alloc_facts[OF al]
  have stk: "stk s vp" using f(2,4) by (simp add: stk_def)
  have rep: "solver_rep u p cs" and ls: "lsep u p vp" and st: "astep s0 p vp (ptr_span out) u"
    and te: "tyeq (ptr_span vp) s0 u" and xs: "xsep u p vp (ptr_span out)" and cv: "heap_w8 u out = cv"
    using I by (simp_all add: cinv_def)
  have rv: "root_ptr_valid (heap_typing u) vp" by (rule root_ptr_valid_cong[OF rv0]) (use te in ‹simp add: tyeq_def›)
  have rel: "lframe (ptr_span vp) u t" unfolding t_def by (rule ivec_stack_release_local[OF stk rv])
  obtain B where b: "sfresh s0 (afp s0 p vp) B" "lframe (afp s0 p vp ∪ B ∪ ptr_span out) s0 u"
      "afp u p vp ⊆ afp s0 p vp ∪ B"
    using st by (auto simp: astep_def)
  have a0: "afp s0 p vp = sfp s p ∪ ptr_span vp" using sfp0 fp0 by (simp add: afp_def)
  have dj: "ptr_span vp ∩ sfp u p = {}" using ls by (auto simp: lsep_def int.fp_def)
  note R = solver_rep_frame[OF rep rel dj]
  have Lall: "lframe (ptr_span vp ∪ (afp s0 p vp ∪ B ∪ ptr_span out) ∪ ptr_span vp) s t"
    by (rule lframe_trans[OF lframe_trans[OF s0fr b(2)] rel])
  have sfA: "sfresh s (sfp s p ∪ ptr_span vp ∪ ptr_span out) (ptr_span vp)" by (auto simp: sfresh_def)
  have sfB: "sfresh s0 (sfp s p ∪ ptr_span vp ∪ ptr_span out) B" using b(1) a0 by (auto simp: sfresh_def)
  have "sfresh s (sfp s p ∪ ptr_span vp ∪ ptr_span out) (ptr_span vp ∪ B)" by (rule sfresh_back[OF s0fr sfB sfA])
  then have sf: "sfresh s (sfp s p ∪ ptr_span out) (ptr_span vp ∪ B)" using f(2) by (auto simp: sfresh_def)
  have L2: "lframe (sfp s p ∪ ptr_span out ∪ (ptr_span vp ∪ B)) s t"
    by (rule lframe_mono[OF Lall]) (use a0 in blast)
  have S2: "sfp t p ⊆ sfp s p ∪ ptr_span out ∪ (ptr_span vp ∪ B)" using R b(3) a0 by (auto simp: afp_def)
  have cs: "cstep s p (ptr_span out) t" unfolding cstep_def using sf L2 S2 by blast
  have dvo: "ptr_span out ∩ ptr_span vp = {}" using xs by (auto simp: xsep_def afp_def int.fp_def)
  have "heap_w8 t out = cv" using lframe_w8_out[OF rel dvo] cv by simp
  then show ?thesis using rv R cs by simp
qed


section ‹‹add_tmp› is not part of the client invariant›

lemma iupd_addtmp_eq: "iupd IAddTmp f cs = cs⦇addtmp := f (addtmp cs)⦈"
  by simp

lemma API_addtmp[simp]: "API F (cs⦇addtmp := W⦈) = API F cs"
  unfolding API_def solver_wf_def
  by (simp add: W0_def W1_def W2_def W3_def W4_def W5_def W6_def W7_def W8_def W9_def W10_def W11_def AINV_def DC_def)

lemma alldec_addtmp[simp]: "alldec (cs⦇addtmp := W⦈) = alldec cs"
  by (simp add: alldec_def)


section ‹‹api_solver_add_tmp››

text ‹The client-level outcome of one add (cf. Top.add_clauses_spec): a
  client step that may write the caller cell ‹*out›; on a normal return the
  solver satisfies ‹API› and ‹alldec› for ‹F0 @ [C]›, keeps the number of
  variables, ‹*out› is ‹ok›, and the state is an ‹inp_add› step from ‹cs›
  except for ‹add_tmp›, which holds the clause as left by the add (the
  copy back); otherwise the solver is release-only (‹Dead›).›
definition cpost :: "formula ⇒ int list ⇒ cst ⇒ lifted_globals ⇒ MsSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "cpost F0 C cs s p out r t ≡ cstep s p (ptr_span out) t ∧
     ((r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ API (F0 @ [C]) cs' ∧ alldec cs' ∧ nv cs' = nv cs ∧
         (heap_w8 t out ≠ 0 ⟷ ok cs') ∧ (¬ ok cs' ⟶ ¬ satisfiable (F0 @ [C])) ∧
         (∃c'' W. cs' = c''⦇addtmp := W⦈ ∧ inp_add pg_rel cs C c'' ∧
            (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [C]) Api c'')))) ∨
      (r = Result 0 ∧ Dead t p))"

lemma cpost_dead: "cstep s p (ptr_span out) t ⟹ solver_rep t p c ⟹ failed c ⟹ cpost F0 C cs s p out (Result 0) t"
  by (auto simp: cpost_def intro: DeadI)

theorem api_solver_add_tmp'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and rng: "∀l∈set (addtmp cs). lit_var l < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "api_solver_add_tmp' p out ∙ s ⦃cpost F0 (addtmp cs) cs s p out⦄"
  unfolding api_solver_add_tmp'_def
  apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d vp vs
  proof -
    have al: "(vp, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" using PA by simp
    let ?C = "addtmp cs"
    have dv: "∀l∈set ?C. dec cs ! lit_var l = 1" using ad rng by (auto simp: alldec_def)
    have wf: "solver_wf cs" using api by (simp add: API_def)
    have eq: "ivp p IAddTmp = PTR(MsIntVec_C) &(p→[''add_tmp_C''])" by simp
    note INIT = c_init[OF rep al xo ro, of vs]
    show ?thesis
      apply (rule runs_to_bind[OF runs_to_weaken[OF INIT]])
      apply (elim conjE)
      subgoal premises PI for r0 s0
      proof -
        have CI: "ms_vec_copy' (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) vp ∙ t ⦃Q⦄"
          if "cinv s0 p vp out c W cv t" "⋀u. cinv s0 p vp out c (addtmp c) cv u ⟹ Q (Result 1) u"
             "Q (Result 0) t" for t c W cv Q
          by (rule runs_to_weaken[OF c_copy_in[OF that(1), unfolded eq]]) (use that(2,3) in auto)
        have CB: "ms_vec_copy' vp (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) ∙ t ⦃Q⦄"
          if "cinv s0 p vp out c W cv t" "⋀u. cinv s0 p vp out (c⦇addtmp := W⦈) W cv u ⟹ Q (Result 1) u"
             "Q (Result 0) t" for t c W cv Q
          by (rule runs_to_weaken[OF c_copy_back[OF that(1), unfolded eq]]) (use that(2,3) in auto)
        have CL: "ms_vec_clear' vp 1 ∙ t ⦃Q⦄"
          if "cinv s0 p vp out c W cv t" "⋀r u. cinv s0 p vp out c [] cv u ⟹ Q r u" for t c W cv Q
          by (rule runs_to_weaken[OF c_clear[OF that(1)]]) (use that(2) in blast)
        have AD: "ms_solver_add_clause' p vp out ∙ t ⦃Q⦄"
          if "cinv s0 p vp out cs ?C cv t"
             "⋀u c' W. cinv s0 p vp out c' W (heap_w8 u out) u ⟹ inp_add pg_rel cs ?C c' ⟹ API (F0 @ [?C]) c' ⟹
                (heap_w8 u out ≠ 0 ⟷ ok c') ⟹ (¬ ok c' ⟶ ¬ satisfiable (F0 @ [?C])) ⟹
                (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [?C]) Api c') ⟹ Q (Result 1) u"
             "⋀u c' W. cinv s0 p vp out c' W (heap_w8 u out) u ⟹ failed c' ⟹ Q (Result 0) u" for t cv Q
          by (rule runs_to_weaken[OF c_add[OF that(1) api dv]]) (use that(2,3) in blast)
        have REL: "root_ptr_valid (heap_typing u) vp ∧ solver_rep (heap_MsIntVec_C.stack_ptr_release 1 vp u) p c ∧
            cstep s p (ptr_span out) (heap_MsIntVec_C.stack_ptr_release 1 vp u) ∧
            heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 vp u) out = cv"
          if "cinv s0 p vp out c W cv u" for u c W cv by (rule c_release[OF that al PI(2-5)])
        note REL' = REL[unfolded One_nat_def]
        have VS: "IS_VALID(MsSolver_C) u p" if "cinv s0 p vp out c W cv u" for u c W cv
          using that solver_rep_valid by (auto simp: cinv_def)
        have RV: "root_ptr_valid (heap_typing u) vp" if "cinv s0 p vp out c W cv u" for u c W cv
          using REL[OF that(1)] by simp
        have RVW: "root_ptr_valid (heap_typing (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u)) vp"
          if "cinv s0 p vp out c W cv u" for u c W cv
          by (rule RV[OF c_fail[OF that(1)]])
        have FAIL: "cpost F0 ?C cs s p out (Result 0) (heap_MsIntVec_C.stack_ptr_release 1 vp u)"
          if "cinv s0 p vp out c W cv u" "failed c" for u c W cv
          using REL[OF that(1)] cpost_dead[of s p out _ c] that(2) by auto
        have OK: "cpost F0 ?C cs s p out (Result 1) (heap_MsIntVec_C.stack_ptr_release 1 vp u)"
          if "cinv s0 p vp out (c'⦇addtmp := W⦈) [] cv u" "inp_add pg_rel cs ?C c'" "API (F0 @ [?C]) c'"
             "(cv ≠ 0 ⟷ ok c')" "(¬ ok c' ⟶ ¬ satisfiable (F0 @ [?C]))"
             "(inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [?C]) Api c')" for u c' W cv
        proof -
          note R = REL[OF that(1)]
          have wf': "solver_wf c'" using that(3) by (simp add: API_def)
          have ad': "alldec c'" by (rule inp_add_alldec[OF that(2) wf wf' ad])
          have nv': "nv c' = nv cs" using inp_add_nv_dv[OF that(2)] by simp
          have E: "∃c'' W'. c'⦇addtmp := W⦈ = c''⦇addtmp := W'⦈ ∧ inp_add pg_rel cs ?C c'' ∧
              (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [?C]) Api c'')"
            using that(2,6) by blast
          have X: "∃cs'. solver_rep (heap_MsIntVec_C.stack_ptr_release 1 vp u) p cs' ∧ API (F0 @ [?C]) cs' ∧
              alldec cs' ∧ nv cs' = nv cs ∧
              (heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 vp u) out ≠ 0 ⟷ ok cs') ∧
              (¬ ok cs' ⟶ ¬ satisfiable (F0 @ [?C])) ∧
              (∃c'' W. cs' = c''⦇addtmp := W⦈ ∧ inp_add pg_rel cs ?C c'' ∧
                 (inp_reach pg_rel F0 Api cs ⟶ inp_reach pg_rel (F0 @ [?C]) Api c''))"
            by (rule exI[of _ "c'⦇addtmp := W⦈"]) (use R that(3-5) ad' nv' E in simp)
          show ?thesis unfolding cpost_def using R X by simp
        qed
        have FAILW: "cpost F0 ?C cs s p out (Result 0) (heap_MsIntVec_C.stack_ptr_release 1 vp
               (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u))"
          if "cinv s0 p vp out c W cv u" for u c W cv
          by (rule FAIL[OF c_fail[OF that]]) simp
        show ?thesis
          supply CI[runs_to_vcg] CB[runs_to_vcg] CL[runs_to_vcg] AD[runs_to_vcg]
          apply (intro conjI allI impI)
           apply (thin_tac "r0 = _")
           apply runs_to_vcg
           apply (rule VS[OF PI(1)])
           apply (rule PI(1))
           apply (all ‹assumption?›)
           apply (all ‹(rule VS, (assumption | rule PI(1)))?›)
           apply (all ‹(rule RVW, assumption)?›)
           apply (all ‹(rule RV, assumption)?›)
           apply (all ‹(rule FAILW[unfolded One_nat_def], assumption)?›)
           apply (all ‹(rule FAIL[unfolded One_nat_def], assumption, assumption)?›)
           apply (all ‹(rule OK[unfolded One_nat_def]; assumption)?›)
          apply (all ‹(simp add: default_unit_def; fail)?›)
          apply (rule PI(1))
          done
      qed
      done
  qed
  done


section ‹Core add wrappers›

lemma cpost_pre: "cstep s p (ptr_span out) t ⟹ cpost F0 C c t p out r u ⟹ cpost F0 C c s p out r u"
  unfolding cpost_def by (blast intro: cstep_trans)

lemma cstep_out:
  fixes out :: "8 word ptr"
  assumes st: "cstep s p {} t" and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "xloc t p (ptr_span out) ∧ root_ptr_valid (heap_typing t) out"
proof -
  obtain A where xt: "xloc t p (ptr_span out)" and fA: "lframe A s t" and dA: "A ∩ ptr_span out = {}"
    using cstep_keep[OF st xo] by blast
  have "∀x∈ptr_span out. heap_typing t x = heap_typing s x" using lframe_typing_out[OF fA] dA by blast
  then show ?thesis using xt root_ptr_valid_cong[OF ro] by simp
qed

text ‹‹s->failed = true; return false›.›
lemma wfail:
  assumes rep: "solver_rep u p c" and st: "cstep s p {} u"
  shows "cpost F0 C c0 s p out (Result 0) (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u)"
proof -
  let ?t = "heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C u p)) u"
  have eq: "?t = dedicated_heap_MsSolver_C_update
                   (upd_fun p (λold. merge_addressable_fields old (failed_C_update (λ_. 1) (heap_MsSolver_C u p)))) u"
    by (rule heap_MsSolver_C_map_keep) (simp add: addr_eq_def)
  have fr: "lframe (ptr_span p) u ?t"
    unfolding eq by (rule lframe_mono[OF lframe_ded_solver0]) (use ptr_span_self[of p] in blast)
  note w = solver_rep_failed_write[OF rep]
  have ps: "ptr_span p ⊆ sfp u p" by (simp add: sfp_def)
  have st1: "cstep u p {} ?t" unfolding cstep_def
    by (rule exI[of _ "{}"]) (use fr ps w in ‹auto simp: sfresh_def elim: lframe_mono›)
  have "cstep s p (ptr_span out) ?t" by (rule cstep_mono[OF cstep_trans[OF st st1]]) simp
  then show ?thesis by (rule cpost_dead[OF _ conjunct1[OF w]]) simp
qed

text ‹After the wrapper filled ‹add_tmp›: the helper.›
lemma add_tmp_tail:
  assumes rep: "solver_rep t p c" and st: "cstep s p {} t" and api: "API F0 c" and ad: "alldec c"
    and rng: "∀l∈set (addtmp c). lit_var l < nv c"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "api_solver_add_tmp' p out ∙ t ⦃cpost F0 (addtmp c) c s p out⦄"
proof -
  note O = cstep_out[OF st xo ro]
  show ?thesis
    by (rule runs_to_weaken[OF api_solver_add_tmp'_spec[OF rep api ad rng O[THEN conjunct1] O[THEN conjunct2]]])
       (rule cpost_pre[OF cstep_mono[OF st]], simp_all)
qed

lemma addtmp_size0:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsSolver_C_map p (λ_. add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)) (heap_MsSolver_C s p)) s) p
           (cs⦇addtmp := []⦈) ∧
         cstep s p {} (heap_MsSolver_C_map p (λ_. add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)) (heap_MsSolver_C s p)) s)"
  using solver_rep_ivec_size_write[OF rep, of IAddTmp 0] by (simp add: sstep_cstep)

lemma addtmp_snoc: "addtmp_update (λxs. xs @ [x]) cs = cs⦇addtmp := addtmp cs @ [x]⦈"
  by (cases cs) simp

lemma addtmp_push:
  assumes rep: "solver_rep s p cs"
  shows "ms_vec_push' (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) (lit_of l) ∙ s ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (cs⦇addtmp := addtmp cs @ [lit_of l]⦈) ∧ cstep s p {} t) ∨ (r = Result 0 ∧ t = s)⦄"
proof -
  have b: "- (2 ^ 31) ≤ lit_of l" "lit_of l < 2 ^ 31" using sint_ge[of "x_C l"] sint_lt[of "x_C l"] by simp_all
  have f: "IAddTmp ≠ IAssigns" "IAddTmp ≠ ITrail" by simp_all
  have eq: "ivp p IAddTmp = PTR(MsIntVec_C) &(p→[''add_tmp_C''])" by simp
  show ?thesis
    by (rule runs_to_weaken[OF ms_vec_push'_solver[OF rep f b, unfolded eq]]) (auto simp: sstep_cstep addtmp_snoc)
qed

lemma addtmp_push_vcg:
  "solver_rep s p cs ⟹ cstep s0 p {} s ⟹
   (⋀t. solver_rep t p (cs⦇addtmp := addtmp cs @ [lit_of l]⦈) ⟹ cstep s0 p {} t ⟹ Q (Result 1) t) ⟹ Q (Result 0) s ⟹
   ms_vec_push' (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) (lit_of l) ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF addtmp_push]) (auto intro: cstep_trans)

lemma wfail_size0:
  assumes rep: "solver_rep s p cs"
  shows "cpost F0 C c0 s p out (Result 0) (heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1)
     (heap_MsSolver_C (heap_MsSolver_C_map p (λ_. add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)) (heap_MsSolver_C s p)) s) p)) s)"
proof -
  let ?u = "heap_MsSolver_C_map p (λ_. add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)) (heap_MsSolver_C s p)) s"
  note Z = addtmp_size0[OF rep]
  have eq: "heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C ?u p)) s =
            heap_MsSolver_C_map p (λ_. failed_C_update (λ_. 1) (heap_MsSolver_C ?u p)) ?u"
    by simp
  show ?thesis unfolding eq by (rule wfail[OF Z[THEN conjunct1] Z[THEN conjunct2]])
qed

lemma tail_vcg:
  assumes "solver_rep t p c" "cstep s p {} t" "API F0 cs" "alldec cs" "c = cs⦇addtmp := C⦈"
    "∀l∈set C. lit_var l < nv cs" "xloc s p (ptr_span out)" "root_ptr_valid (heap_typing s) out"
  shows "api_solver_add_tmp' p out ∙ t ⦃cpost F0 C (cs⦇addtmp := C⦈) s p out⦄"
  using add_tmp_tail[of t p "cs⦇addtmp := C⦈" s F0 out] assms by simp

theorem ms_solver_add_unit'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and rng: "lit_var (lit_of l) < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_unit' p l out ∙ s ⦃cpost F0 [lit_of l] (cs⦇addtmp := [lit_of l]⦈) s p out⦄"
proof -
  note Z = addtmp_size0[OF rep]
  show ?thesis
    unfolding ms_solver_add_unit'_def
    supply addtmp_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail[OF rep cstep_refl])
    apply (rule Z[THEN conjunct1])
    apply (rule Z[THEN conjunct2])
    apply (rule tail_vcg[OF _ _ api ad _ _ xo ro], assumption, assumption, simp, simp add: rng)
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail_size0[OF rep])
    done
qed


theorem ms_solver_add_binary'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and rng: "lit_var (lit_of a) < nv cs" "lit_var (lit_of b) < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_binary' p a b out ∙ s ⦃cpost F0 [lit_of a, lit_of b] (cs⦇addtmp := [lit_of a, lit_of b]⦈) s p out⦄"
proof -
  note Z = addtmp_size0[OF rep]
  show ?thesis
    unfolding ms_solver_add_binary'_def
    supply addtmp_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail[OF rep cstep_refl])
    apply (rule Z[THEN conjunct1])
    apply (rule Z[THEN conjunct2])
    apply assumption
    apply assumption
    apply (rule tail_vcg[OF _ _ api ad _ _ xo ro], assumption, assumption, simp, simp add: rng)
    apply (rule solver_rep_valid, assumption)
    apply (rule wfail, assumption, assumption)
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail_size0[OF rep])
    done
qed

theorem ms_solver_add_ternary'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and rng: "lit_var (lit_of a) < nv cs" "lit_var (lit_of b) < nv cs" "lit_var (lit_of c) < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_ternary' p a b c out ∙ s
           ⦃cpost F0 [lit_of a, lit_of b, lit_of c] (cs⦇addtmp := [lit_of a, lit_of b, lit_of c]⦈) s p out⦄"
proof -
  note Z = addtmp_size0[OF rep]
  show ?thesis
    unfolding ms_solver_add_ternary'_def
    supply addtmp_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail[OF rep cstep_refl])
    apply (rule Z[THEN conjunct1])
    apply (rule Z[THEN conjunct2])
    apply assumption
    apply assumption
    apply assumption
    apply assumption
    apply (rule tail_vcg[OF _ _ api ad _ _ xo ro], assumption, assumption, simp, simp add: rng)
    apply (rule solver_rep_valid, assumption)
    apply (rule wfail, assumption, assumption)
    apply (rule solver_rep_valid, assumption)
    apply (rule wfail, assumption, assumption)
    apply (rule solver_rep_valid[OF rep])
    apply (rule wfail_size0[OF rep])
    done
qed


text ‹‹ms_vec_copy(literals, &s->add_tmp)› from a caller vector.›
lemma addtmp_copy_from:
  assumes rep: "solver_rep u p c" and il: "irep u lp W" and ls: "lsep u p lp"
  shows "ms_vec_copy' lp (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) ∙ u ⦃λr t.
     (r = Result 1 ∧ solver_rep t p (c⦇addtmp := W⦈) ∧ cstep u p {} t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  let ?a = "ivp p IAddTmp"
  have eq: "?a = PTR(MsIntVec_C) &(p→[''add_tmp_C''])" by simp
  have ra: "int.rep u ?a (map word_of_int (addtmp c))"
    using solver_rep_ivec_rep[OF rep, of IAddTmp] by simp_all
  have fa: "int.fp u ?a ⊆ sfp u p" using cfp_sfp[of u p "CI IAddTmp"] by simp
  have dl: "int.fp u lp ∩ sfp u p = {}" using ls by (simp add: lsep_def)
  have dis: "int.fp u lp ∩ int.fp u ?a = {}" using fa dl by blast
  have ne: "lp ≠ ?a" using dis ptr_span_self[of lp] unfolding int.fp_def by blast
  have iw: "irange W" using il by (simp add: irep_def)
  have dj: "ptr_span p ∩ int.blk u ?a = {}" by (rule solver_rep_ivec_dj[OF rep])
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_copy'_sd[OF ra solver_rep_valid[OF rep] dj, of lp]
              ms_vec_copy'_spec[OF irep_rep[OF il] ra dis]]
  show ?thesis
  proof (rule runs_to_weaken[OF F[unfolded eq]], goal_cases)
    case (1 r t)
    show ?case
    proof (cases "r = Result 1")
      case False then show ?thesis using 1 ne by auto
    next
      case True
      then have na: "int.rep t ?a (map word_of_int W)" and fr: "lframe (int.fp u ?a ∪ int.blk t ?a) u t"
        and fi: "fresh_in u (int.fp u ?a) (int.blk t ?a)" and de: "sd_eq p u t" using 1 ne by auto
      have sf: "sfresh u (int.fp u ?a) (int.blk t ?a)" by (rule fresh_in_sfresh[OF fi])
      have new: "irep t ?a W" using na iw by (simp add: irep_def)
      have k: "solver_rep t p (iupd IAddTmp (λ_. W) c) ∧ sfp t p ⊆ sfp u p ∪ int.blk t ?a"
        by (rule solver_rep_upd_ivec[where X = "{}", OF rep fr _ sf _ new _ sd_eq_sded[OF de]]) simp_all
      have ss: "sstep u p {} t"
        by (rule sstepI[OF fr _ sfresh_mono[OF sf fa subset_refl]]) (use fa k in auto)
      show ?thesis using True k sstep_cstep[OF ss] by simp
    qed
  qed
qed

lemma addtmp_ne:
  assumes rep: "solver_rep s p cs" and ls: "lsep s p lp"
  shows "lp ≠ PTR(MsIntVec_C) &(p→[''add_tmp_C''])"
proof
  assume e: "lp = PTR(MsIntVec_C) &(p→[''add_tmp_C''])"
  have "ptr_span (ivp p IAddTmp) ⊆ sfp s p" using cfp_sfp[of s p "CI IAddTmp"] by (auto simp: int.fp_def)
  moreover have "ptr_span lp ∩ sfp s p = {}" using ls by (auto simp: lsep_def int.fp_def)
  ultimately show False using e ptr_span_self[of lp] by auto
qed

theorem ms_solver_add_copy'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and il: "irep s lp C" and ls: "lsep s p lp" and rng: "∀l∈set C. lit_var l < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_copy' p lp out ∙ s ⦃cpost F0 C (cs⦇addtmp := C⦈) s p out⦄"
proof -
  have ne: "lp ≠ PTR(MsIntVec_C) &(p→[''add_tmp_C''])" by (rule addtmp_ne[OF rep ls])
  have CP: "ms_vec_copy' lp (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) ∙ s ⦃Q⦄"
    if "⋀t. solver_rep t p (cs⦇addtmp := C⦈) ⟹ cstep s p {} t ⟹ Q (Result 1) t" "Q (Result 0) s" for Q
    by (rule runs_to_weaken[OF addtmp_copy_from[OF rep il ls]]) (use that in auto)
  show ?thesis
    unfolding ms_solver_add_copy'_def
    supply CP[runs_to_vcg] ne[simp]
    apply runs_to_vcg
    apply (all ‹(rule solver_rep_valid[OF rep])?›)
    apply (all ‹(rule wfail[OF rep cstep_refl])?›)
    apply (all ‹(rule tail_vcg[OF _ _ api ad _ _ xo ro], assumption, assumption, simp, simp add: rng)?›)
    done
qed




text ‹The caller's literal array ‹literals[0..count)› of ‹ms_solver_add_literals›.›
definition alits_ok :: "lifted_globals ⇒ MsSolver_C ptr ⇒ MsLit_C ptr ⇒ nat ⇒ bool" where
  "alits_ok s p a n ≡ ∀i<n. root_ptr_valid (heap_typing s) (a +⇩p int i) ∧ xloc s p (ptr_span (a +⇩p int i))"

definition alits_val :: "lifted_globals ⇒ MsLit_C ptr ⇒ nat ⇒ int list" where
  "alits_val s a n = map (λi. lit_of (heap_MsLit_C s (a +⇩p int i))) [0..<n]"

lemma lits_cell:
  assumes lo: "alits_ok s p a n" and st: "cstep s p {} u" and i: "i < n"
  shows "IS_VALID(MsLit_C) u (a +⇩p int i) ∧ heap_MsLit_C u (a +⇩p int i) = heap_MsLit_C s (a +⇩p int i)"
proof -
  have rv: "root_ptr_valid (heap_typing s) (a +⇩p int i)" and xl: "xloc s p (ptr_span (a +⇩p int i))"
    using lo i by (auto simp: alits_ok_def)
  obtain A where fA: "lframe A s u" and dA: "A ∩ ptr_span (a +⇩p int i) = {}" using cstep_keep[OF st xl] by blast
  have "∀x∈ptr_span (a +⇩p int i). heap_typing u x = heap_typing s x" using lframe_typing_out[OF fA] dA by blast
  then have "root_ptr_valid (heap_typing u) (a +⇩p int i)" by (rule root_ptr_valid_cong[OF rv, rotated]) 
  moreover have "heap_MsLit_C u (a +⇩p int i) = heap_MsLit_C s (a +⇩p int i)"
    using fA dA by (simp add: lframe_def heaps_agree_def Int_commute)
  ultimately show ?thesis using core.root_ptr_valid_ptr_valid by blast
qed

lemma addtmp_size0u:
  assumes rep: "solver_rep s p cs"
  shows "solver_rep (heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''add_tmp_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''add_tmp_C'']))))) s) p (cs⦇addtmp := []⦈) ∧
         cstep s p {} (heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''add_tmp_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''add_tmp_C'']))))) s)"
proof -
  have e0: "heap_MsIntVec_C_update (λh. h(PTR(MsIntVec_C) &(p→[''add_tmp_C'']) :=
            MsIntVec_C.size_C_update (λ_. 0) (h (PTR(MsIntVec_C) &(p→[''add_tmp_C'']))))) s =
            heap_MsSolver_C_map p (λ_. isfld IAddTmp (MsIntVec_C.size_C_update (λ_. 0)) (heap_MsSolver_C s p)) s"
    unfolding solver_map_ivec by simp
  show ?thesis unfolding e0 using solver_rep_ivec_size_write[OF rep, of IAddTmp 0] by (simp add: sstep_cstep)
qed

lemma alits_val_Suc: "alits_val s a (Suc k) = alits_val s a k @ [lit_of (heap_MsLit_C s (a +⇩p int k))]"
  by (simp add: alits_val_def)

lemma fill_spec:
  assumes rep: "solver_rep s p cs" and lo: "alits_ok s p a (unat n)"
  shows "fill' (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) a n ∙ s ⦃λr t. cstep s p {} t ∧
     ((r = Result 1 ∧ solver_rep t p (cs⦇addtmp := alits_val s a (unat n)⦈)) ∨ (r = Result 0 ∧ (∃c. solver_rep t p c)))⦄"
proof -
  note Z = addtmp_size0u[OF rep]
  have eqv: "IS_VALID(MsIntVec_C) s (PTR(MsIntVec_C) &(p→[''add_tmp_C'']))"
    using solver_ivp_valid[OF solver_rep_valid[OF rep], of IAddTmp] by simp
  show ?thesis
    unfolding fill'_def
    apply runs_to_vcg
     apply (rule eqv)
    apply (rule runs_to_whileLoop_exn'[where
          I="λr u. (∀i. r = Result i ⟶ unat i ≤ unat n ∧ cstep s p {} u ∧ solver_rep u p (cs⦇addtmp := alits_val s a (unat i)⦈)) ∧
                   (∀e. r = Exn e ⟶ e = 0 ∧ cstep s p {} u ∧ (∃c. solver_rep u p c))" and
          R="measure (λ(i, u). unat n - unat i)"])
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and st: "cstep s p {} u" and ru: "solver_rep u p (cs⦇addtmp := alits_val s a (unat i)⦈)"
        using P(1) by simp_all
      have lt: "unat i < unat n" using P(2) by (simp add: word_less_nat_alt)
      note C = lits_cell[OF lo st lt]
      have ui: "uint i = int (unat i)" by (rule uint_nat)
      have C': "IS_VALID(MsLit_C) u (a +⇩p uint i)" "heap_MsLit_C u (a +⇩p uint i) = heap_MsLit_C s (a +⇩p int (unat i))"
        using C by (simp_all only: ui)
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unatSuc2[OF less_is_non_zero_p1[OF P(2)]])
      have E: "alits_val s a (unat i) @ [lit_of (heap_MsLit_C u (a +⇩p uint i))] = alits_val s a (unat (i + 1))"
        by (simp only: i1 alits_val_Suc C'(2))
      have M: "unat n - unat (i + 1) < unat n - unat i" using i1 lt by simp
      have L: "unat (i + 1) ≤ unat n" using i1 lt by simp
      show ?thesis
        supply addtmp_push_vcg[runs_to_vcg]
        apply runs_to_vcg
             apply (rule C'(1))
            apply (rule ru)
           apply (rule st)
        using L M E st ru by auto
    qed
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and st: "cstep s p {} u" and ru: "solver_rep u p (cs⦇addtmp := alits_val s a (unat i)⦈)"
        using P(1) by simp_all
      have "unat n ≤ unat i" using P(2) by (simp add: word_less_nat_alt not_less)
      then have "i = n" using le by (metis le_antisym word_unat.Rep_inject)
      then show ?thesis using st ru by runs_to_vcg simp
    qed
    subgoal premises P for e u using P by runs_to_vcg auto
     apply simp
    using Z by (simp add: alits_val_def)
qed


theorem ms_solver_add_literals'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and lo: "alits_ok s p a (unat n)" and rng: "∀l∈set (alits_val s a (unat n)). lit_var l < nv cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_literals' p a n out ∙ s
           ⦃cpost F0 (alits_val s a (unat n)) (cs⦇addtmp := alits_val s a (unat n)⦈) s p out⦄"
proof -
  have FL: "fill' (PTR(MsIntVec_C) &(p→[''add_tmp_C''])) a n ∙ s ⦃Q⦄"
    if "⋀t. solver_rep t p (cs⦇addtmp := alits_val s a (unat n)⦈) ⟹ cstep s p {} t ⟹ Q (Result 1) t"
       "⋀t c. solver_rep t p c ⟹ cstep s p {} t ⟹ Q (Result 0) t" for Q
    by (rule runs_to_weaken[OF fill_spec[OF rep lo]]) (use that in auto)
  show ?thesis
    unfolding ms_solver_add_literals'_def
    supply FL[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule solver_rep_valid[OF rep])?›)
    apply (all ‹(rule wfail[OF rep cstep_refl])?›)
    apply (all ‹(rule tail_vcg[OF _ _ api ad _ _ xo ro], assumption, assumption, simp, simp add: rng)?›)
    apply (all ‹(rule solver_rep_valid, assumption)?›)
    apply (all ‹(rule wfail, assumption, assumption)?›)
    done
qed

theorem ms_solver_add_empty'_spec:
  assumes rep: "solver_rep s p cs" and api: "API F0 cs" and ad: "alldec cs"
    and xo: "xloc s p (ptr_span out)" and ro: "root_ptr_valid (heap_typing s) out"
  shows "ms_solver_add_empty' p out ∙ s ⦃cpost F0 [] (cs⦇addtmp := []⦈) s p out⦄"
  unfolding ms_solver_add_empty'_def
  using ms_solver_add_literals'_spec[OF rep api ad _ _ xo ro, of NULL 0]
  by (simp add: alits_ok_def alits_val_def)


section ‹Simplifier: the stack-local copy of ‹add_tmp››

text ‹We reuse the frame invariant ‹ainv› of Simp_Elim2 (the A13 resolvent
  add of ‹ms_simp_eliminate_var›), anchored at the entry state (‹okeep q s›:
  ‹sdisj› and the occurrence vector header).›

abbreviation sfailw :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals" where
  "sfailw q u ≡ heap_MsSimpSolver_C_map q (λ_. base_C_update (failed_C_update (λa. 1)) (heap_MsSimpSolver_C u q)) u"

text ‹‹s->base.failed = true›.›
lemma sfailw_rep:
  assumes r: "sr.simp_rep u q ss"
  shows "sr.simp_rep (sfailw q u) q (ss⦇sb := (sb ss)⦇failed := True⦈⦈) ∧ sr.ssfp (sfailw q u) q = sr.ssfp u q ∧
         lframe (ptr_span q) u (sfailw q u) ∧ heap_typing (sfailw q u) = heap_typing u ∧
         ghost'state_'' (sfailw q u) = ghost'state_'' u ∧ odata (sfailw q u) (socc q) = odata u (socc q)"
proof -
  note rb = sr.simp_rep_base[OF r]
  have W: "sr.simp_rep (sfailw q u) q (ss⦇sb := (sb ss)⦇failed := True⦈⦈) ∧ sr.ssfp (sfailw q u) q = sr.ssfp u q"
    by (rule sr.simp_rep_base_scalar_write[OF r])
       (use solver_rep_scalars_heap[OF rb] solver_rep_nv[OF rb] sr.simp_rep_ctx[OF r] in
         ‹simp_all add: addr_eq_def scalars_fields_def›)
  have ae: "addr_eq (failed_C_update (λa. 1) (heap_MsSolver_C u (bp q))) (heap_MsSolver_C u (bp q))"
    by (simp add: addr_eq_def)
  note eq = simp_map_base_scalar[of "failed_C_update (λa. 1)" u q, OF ae]
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update
       (upd_fun q (λold. merge_addressable_fields old (base_C_update (failed_C_update (λa. 1)) (heap_MsSimpSolver_C u q)))) u"
  have f1: "lframe {ptr_val q} u ?s0" by (rule lframe_ded_simp0)
  have ae0: "addr_eq (failed_C_update (λa. 1) (heap_MsSolver_C u (bp q))) (heap_MsSolver_C ?s0 (bp q))" using ae by simp
  have f2: "lframe {ptr_val q} ?s0 (heap_MsSolver_C_map (bp q) (λ_. failed_C_update (λa. 1) (heap_MsSolver_C u (bp q))) ?s0)"
    unfolding heap_MsSolver_C_map_keep[OF ae0] by (rule lframe_ded_solver0[of "bp q" ?s0, unfolded bp_val])
  have fr: "lframe (ptr_span q) u (sfailw q u)"
    unfolding eq by (rule lframe_mono[OF lframe_trans[OF f1 f2]]) (use ptr_span_self[of q] in simp)
  show ?thesis using W fr unfolding eq by (simp add: heap_MsSolver_C_map_keep[OF ae0])
qed


lemma q_span_ssfp: "ptr_span q ⊆ sr.ssfp s q"
  by (auto simp: sr.ssfp_def sr.sofp_def sfp_def)

lemma a_fail:
  assumes A: "ainv q inz s0 p d cp ss W cv u"
  shows "ainv q inz s0 p d cp (ss⦇sb := (sb ss)⦇failed := True⦈⦈) W cv (sfailw q u)"
proof -
  have r: "sr.simp_rep u q ss" and k: "okeep q inz u" and il: "irep u p W" and dl: "int.fp u p ∩ sr.ssfp u q = {}"
    and ty: "∀x∈ptr_span p. heap_typing u x = d x" and tyc: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y"
    and cv: "heap_w8 u cp = cv" and D: "afr q s0 p (ptr_span cp) u"
    and dcp: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}"
    using A by (simp_all add: ainv_def)
  note F = sfailw_rep[OF r]
  have qs: "ptr_span q ⊆ sr.ssfp u q" by (rule q_span_ssfp)
  have dq: "ptr_span q ∩ int.fp u p = {}" using qs dl by blast
  note IF = irep_frame[OF il conjunct1[OF conjunct2[OF conjunct2[OF F]]] dq]
  have ok: "okeep q inz (sfailw q u)" using k F by (simp add: okeep_def sdisj_def)
  have cvt: "heap_w8 (sfailw q u) cp = cv" using lframe_w8_out[OF conjunct1[OF conjunct2[OF conjunct2[OF F]]]] dcp qs cv by blast
  have Dt: "afr q s0 p (ptr_span cp) (sfailw q u)"
    by (rule afr_same[OF D conjunct1[OF conjunct2[OF conjunct2[OF F]]]]) (use qs F IF in auto)
  show ?thesis unfolding ainv_def using F IF ok cvt Dt ty tyc dcp dl by simp
qed

text ‹‹ms_simp_add_clause(s, &clause, out)› on the stack vector: Simp_Elim2's
  ‹a_add› without the ‹lrn = []› premise (the learnt-clause conditions of
  ‹ms_simp_add_clause'_full_lpk› instead), and with the frame fact
  ‹ms_simp_add_clause'_ok› (Simp_Elim_Frames) in place of ‹ocp_hyp›.›
lemma a_add2:
  fixes inz :: lifted_globals
  assumes A: "ainv q inz s0 p d cp ss C cv t" and rc: "root_ptr_valid (heap_typing s0) cp"
    and ed: "elim_fn_distinct"
    and w: "simp_wf_full H Gs R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rp: "root_ptr_valid d p"
  shows "ms_simp_add_clause' q p cp ∙ t ⦃λr u. ∃ss' W cv'. ainv q inz s0 p d cp ss' W cv' u ∧
     ((r = Result 1 ∧ simp_wf_full H (Gs @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧
         sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧ (cv' ≠ 0 ⟷ ok (sb ss'))) ∨
      (r = Result 0 ∧ failed (sb ss')))⦄"
proof -
  have r: "sr.simp_rep t q ss" and k: "okeep q inz t" and il: "irep t p C" and dl: "int.fp t p ∩ sr.ssfp t q = {}"
    and ty: "∀x∈ptr_span p. heap_typing t x = d x" and tyc: "∀y∈ptr_span cp. heap_typing t y = heap_typing s0 y"
    and D: "afr q s0 p (ptr_span cp) t" and dcp: "ptr_span cp ∩ (sr.ssfp t q ∪ int.fp t p) = {}"
    using A by (simp_all add: ainv_def)
  note C = ainv_cell[OF A rc]
  have sd: "sdisj q t" by (rule okeep_sdisj[OF k])
  have ls: "lsep t (bp q) p" using dl int_blk_not_stack[OF irep_rep[OF il]] sr.sfp_ssfp[of t q] by (auto simp: lsep_def)
  have dlo: "int.fp t p ∩ sr.sofp t q = {}" using dl sr.sofp_ssfp[of t q] by blast
  note ADD = ms_simp_add_clause'_full_lpk[OF r sd ed w d0 nrc lent lel il ls dlo C(1) dcp]
  note F = runs_to_partial_runs_to_fuse[OF ms_simp_add_clause'_ok[OF k, of p cp] ADD]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res u)
    have ku: "okeep q inz u" and tyP: "∀x∈ptr_span p. heap_typing u x = heap_typing t x"
      and du: "int.fp u p ∩ sr.ssfp u q = {}" and st: "sastep q p (ptr_span cp) t u"
      and tycu0: "∀y∈ptr_span cp. heap_typing u y = heap_typing t y" using 1 by (simp_all add: lpk_def)
    obtain W where iu: "irep u p W" using 1 by blast
    obtain B where b: "sfresh t (sr.ssfp t q ∪ int.fp t p) B" "lframe (sr.ssfp t q ∪ int.fp t p ∪ B ∪ ptr_span cp) t u"
        "sr.ssfp u q ∪ int.fp u p ⊆ sr.ssfp t q ∪ int.fp t p ∪ B"
      using st by (auto simp: sastep_def)
    have Du: "afr q s0 p (ptr_span cp) u" by (rule afr_step[OF D b(1) b(2) b(3) subset_refl C(2)])
    have dcu: "ptr_span cp ∩ (sr.ssfp u q ∪ int.fp u p) = {}" by (rule sastep_avoid[OF st C(2)])
    have tyu: "∀x∈ptr_span p. heap_typing u x = d x" using tyP ty by simp
    have tycu: "∀y∈ptr_span cp. heap_typing u y = heap_typing s0 y" using tycu0 tyc by simp
    have AI: "ainv q inz s0 p d cp ss' W (heap_w8 u cp) u" if "sr.simp_rep u q ss'" for ss'
      unfolding ainv_def using that ku iu du tyu tycu dcu Du by simp
    show ?case
    proof (cases "res = Result 1")
      case True
      then obtain ss' where s': "sr.simp_rep u q ss'" "simp_wf_full H (Gs @ [C]) R X Z ss'" "tlim (sb ss') = []"
          "s_use_rcheck ss' = s_use_rcheck ss" "sacfr ss ss'" "s_bwd_assigns ss' = s_bwd_assigns ss" "sacoc C ss ss'"
          "s_use_simp ss' = s_use_simp ss" "heap_w8 u cp ≠ 0 ⟷ ok (sb ss')" "sakeep ss ss'"
        using 1 by auto
      show ?thesis using AI[OF s'(1)] s' True by blast
    next
      case False
      then have "sr.SDead u q" using 1 by auto
      then obtain ss' where "sr.simp_rep u q ss'" "failed (sb ss')" by (auto simp: sr.SDead_def)
      then show ?thesis using AI 1 False by blast
    qed
  qed
qed


section ‹‹api_simp_add_tmp››

text ‹Outcome of one simplifier add through ‹add_tmp›: the frame (‹okeep›
  anchored at the entry state, so ‹sdisj› holds; an ‹nstep› writing only
  ‹*out›; the typing of ‹*out› kept); on a normal return the simplifier
  invariant ‹simp_wf_full2› holds for ‹F @ [C]› and ‹*out› reports ‹ok›;
  otherwise the simplifier is release-only (‹SDead›).›
definition spost :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ int list ⇒ sst ⇒ lifted_globals ⇒
    MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "spost H F R X Z C ss s q out r t ≡ okeep q s t ∧ nstep q (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧
     ((r = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full2 H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧ sacoc C ss ss' ∧
         s_use_simp ss' = s_use_simp ss ∧ (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (r = Result 0 ∧ sr.SDead t q))"

theorem api_simp_add_tmp'_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "api_simp_add_tmp' q out ∙ s ⦃spost H F R X Z (addtmp (sb ss)) ss s q out⦄"
  unfolding api_simp_add_tmp'_def
  apply (rule MsIntVec_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d p vs
  proof -
    have al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsIntVec_C) (heap_typing s)" using PA by simp
    let ?s1 = "heap_MsIntVec_C.stack_ptr_acquire 1 vs p d s"
    let ?C = "addtmp (sb ss)"
    have w: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w2 by (simp_all add: simp_wf_full2_def)
    have tu: "s_use_simp ss ⟹ s_tmpunit ss ∈ arefs (ar (sb ss))" by (rule tmpunit_aref[OF w])
    note f = hb_stack_alloc_facts[OF al]
    note a = ivec_stack_acquire[OF al, of vs]
    have k: "okeep q s s" using sd by (simp add: okeep_def)
    have v1: "IS_VALID(MsIntVec_C) ?s1 p" using core.root_ptr_valid_ptr_valid[OF f(3)] a by simp
    have dps: "ptr_span p ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r] f(2) by blast
    have r1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp s q"
      by (rule sr.simp_rep_frame[OF r conjunct1[OF a]]) (use dps in ‹simp add: Int_commute›)
    have k1: "okeep q s ?s1"
      by (rule okeep_frame[OF k sskeep_sdisj[OF sk_acq_MsIntVec_C[OF sskeep_refl[OF sd] al]] conjunct1[OF a]])
         (use dps socc_ssfp[OF r] in blast)
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
    have cpp: "ptr_span out ∩ ptr_span p = {}" using root_valid_not_stack_free[OF rc nsb] f(2) by blast
    have tyc1: "∀y∈ptr_span out. heap_typing ?s1 y = heap_typing s y"
    proof
      fix y assume y: "y ∈ ptr_span out"
      then have "y ∉ ptr_span p" using cpp by blast
      then show "heap_typing ?s1 y = heap_typing s y" using lframe_typing_out[OF conjunct1[OF a]] by simp
    qed
    have dc1: "ptr_span out ∩ (sr.ssfp ?s1 q ∪ ptr_span p) = {}" using dc cpp r1 by blast
    have D0: "ms_vec_init' p ∙ ?s1 ⦃λr t. ainv q s s p d out ss [] (heap_w8 ?s1 out) t⦄"
      by (rule a_init[OF conjunct1[OF r1] k1 _ v1]) (use dps r1 a f(2) tyc1 dc1 in simp_all)
    have rp: "root_ptr_valid d p" by (rule f(3))
    have eq: "ivp (bp q) IAddTmp = PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])" by simp
    have CI: "ms_vec_copy' (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) p ∙ t ⦃Q⦄"
      if "ainv q s s p d out ss0 W cv t" "⋀u. ainv q s s p d out ss0 (iget IAddTmp (sb ss0)) cv u ⟹ Q (Result 1) u"
         "Q (Result 0) t" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_copy_in[OF that(1) rc, unfolded eq]]) (use that(2,3) in blast)
    have CB: "ms_vec_copy' p (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) ∙ t ⦃Q⦄"
      if "ainv q s s p d out ss0 W cv t"
         "⋀u. ainv q s s p d out (ss0⦇sb := iupd IAddTmp (λ_. W) (sb ss0)⦈) W cv u ⟹ Q (Result 1) u"
         "Q (Result 0) t" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_copy_back[OF that(1) rc, unfolded eq]]) (use that(2,3) in blast)
    have CL: "ms_vec_clear' p 1 ∙ t ⦃Q⦄"
      if "ainv q s s p d out ss0 W cv t" "⋀r u. ainv q s s p d out ss0 [] cv u ⟹ Q r u" for t ss0 W cv Q
      by (rule runs_to_weaken[OF a_clear[OF that(1)]]) (use that(2) in blast)
    have AD: "ms_simp_add_clause' q p out ∙ t ⦃Q⦄"
      if "ainv q s s p d out ss ?C cv t"
        "⋀u ss' W cv'. ainv q s s p d out ss' W cv' u ⟹ simp_wf_full H (F @ [?C]) R X Z ss' ⟹
            tlim (sb ss') = [] ⟹ s_use_rcheck ss' = s_use_rcheck ss ⟹ sacfr ss ss' ⟹ sakeep ss ss' ⟹
            s_bwd_assigns ss' = s_bwd_assigns ss ⟹ sacoc ?C ss ss' ⟹
            s_use_simp ss' = s_use_simp ss ⟹ (cv' ≠ 0 ⟷ ok (sb ss')) ⟹ Q (Result 1) u"
        "⋀u ss' W cv'. ainv q s s p d out ss' W cv' u ⟹ failed (sb ss') ⟹ Q (Result 0) u" for t cv Q
      by (rule runs_to_weaken[OF a_add2[OF that(1) rc ed w d0 nrc lent lel rp]]) (use that(2,3) in blast)
    have REL: "root_ptr_valid (heap_typing u) p ∧ okeep q s (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
        sr.simp_rep (heap_MsIntVec_C.stack_ptr_release 1 p u) q ss0 ∧
        nstep q (ptr_span out) s (heap_MsIntVec_C.stack_ptr_release 1 p u) ∧
        (∀y∈ptr_span out. heap_typing (heap_MsIntVec_C.stack_ptr_release 1 p u) y = heap_typing s y) ∧
        heap_w8 (heap_MsIntVec_C.stack_ptr_release 1 p u) out = cv"
      if "ainv q s s p d out ss0 W cv u" for u ss0 W cv by (rule a_release[OF that al sd])
    have VS: "IS_VALID(MsSimpSolver_C) u q" if "ainv q s s p d out ss0 W cv u" for u ss0 W cv
      using that sr.simp_rep_valid by (auto simp: ainv_def)
    have RV: "root_ptr_valid (heap_typing u) p" if "ainv q s s p d out ss0 W cv u" for u ss0 W cv
      using REL[OF that] by simp
    have RVW: "root_ptr_valid (heap_typing (sfailw q u)) p" if "ainv q s s p d out ss0 W cv u" for u ss0 W cv
      by (rule RV[OF a_fail[OF that]])
    have FAIL: "spost H F R X Z ?C ss s q out (Result 0) (heap_MsIntVec_C.stack_ptr_release 1 p u)"
      if "ainv q s s p d out ss0 W cv u" "failed (sb ss0)" for u ss0 W cv
      using REL[OF that(1)] that(2) by (auto simp: spost_def intro: sr.SDeadI)
    have FAILW: "spost H F R X Z ?C ss s q out (Result 0) (heap_MsIntVec_C.stack_ptr_release 1 p (sfailw q u))"
      if "ainv q s s p d out ss0 W cv u" for u ss0 W cv
      by (rule FAIL[OF a_fail[OF that]]) simp
    have OK: "spost H F R X Z ?C ss s q out (Result 1) (heap_MsIntVec_C.stack_ptr_release 1 p u)"
      if "ainv q s s p d out (ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈) [] cv u" "simp_wf_full H (F @ [?C]) R X Z ss1"
         "tlim (sb ss1) = []" "s_use_rcheck ss1 = s_use_rcheck ss" "sacfr ss ss1" "sakeep ss ss1"
         "sacoc ?C ss ss1" "s_use_simp ss1 = s_use_simp ss" "(cv ≠ 0 ⟷ ok (sb ss1))" for u ss1 W cv
    proof -
      note R = REL[OF that(1)]
      have q1: "qnt ss1" by (rule sacfr_qnt[OF that(5) qn tu])
      have W2: "simp_wf_full2 H (F @ [?C]) R X Z (ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈)"
        using that(2) q1 by (simp add: simp_wf_full2_def qnt_def)
      show ?thesis unfolding spost_def
        apply (intro conjI disjI1)
        using R apply simp_all
        apply (rule exI[of _ "ss1⦇sb := (sb ss1)⦇addtmp := W⦈⦈"])
        using R W2 that by simp
    qed
    show ?thesis
      supply D0[unfolded One_nat_def, THEN runs_to_weaken, runs_to_vcg] CI[runs_to_vcg] CB[runs_to_vcg]
             CL[runs_to_vcg] AD[runs_to_vcg]
      apply runs_to_vcg
      apply (all ‹assumption?›)
      apply (all ‹(rule VS, assumption)?›)
      apply (all ‹(rule RVW, assumption)?›)
      apply (all ‹(rule RV, assumption)?›)
      apply (all ‹(rule FAILW[unfolded One_nat_def], assumption)?›)
      apply (all ‹(rule FAIL[unfolded One_nat_def], assumption, assumption)?›)
      apply (all ‹(rule OK[unfolded One_nat_def]; assumption)?›)
      done
  qed
  done


section ‹Simplifier add wrappers›

lemma simp_step_nstep:
  assumes 1: "simp_step q s u" and 2: "nstep q X u t"
  shows "nstep q X s t"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: simp_step_def)
  obtain B2 where b2: "sfresh u (sr.ssfp u q) B2" "lframe (sr.ssfp u q ∪ B2 ∪ X) u t" "sr.ssfp t q ⊆ sr.ssfp u q ∪ B2"
    using 2 by (auto simp: nstep_def)
  have f: "sfresh s (sr.ssfp s q) (B1 ∪ B2)"
    by (rule sfresh_trans_step[where X="{}", OF _ _ b1(3) b2(1)]) (use b1 in auto)
  have "lframe (sr.ssfp s q ∪ (B1 ∪ B2) ∪ X) s t"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  then show ?thesis unfolding nstep_def using f b1(3) b2(3) by blast
qed

lemma out_step:
  fixes out :: "8 word ptr"
  assumes st: "simp_step q s u" and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "(∀y∈ptr_span out. heap_typing u y = heap_typing s y) ∧ root_ptr_valid (heap_typing u) out ∧
         ptr_span out ∩ sr.ssfp u q = {}"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B1"
    using st by (auto simp: simp_step_def)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have ok: "∀a∈ptr_span out. fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)" by (rule ev_root_cell_ok[OF rc nsb])
  have dB: "ptr_span out ∩ B1 = {}" using ok dc b1(1) by (fastforce simp: sfresh_def)
  have ty: "∀y∈ptr_span out. heap_typing u y = heap_typing s y"
    using lframe_typing_out[OF b1(2)] dB dc by blast
  show ?thesis using ty root_ptr_valid_cong[OF rc] dB dc b1(3) by auto
qed

lemma spost_pre:
  fixes out :: "8 word ptr"
  assumes k: "okeep q s u" and st: "simp_step q s u" and rc: "root_ptr_valid (heap_typing s) out"
    and dc: "ptr_span out ∩ sr.ssfp s q = {}" and P: "spost H F R X Z C ss u q out r t"
  shows "spost H F R X Z C ss s q out r t"
proof -
  note O = out_step[OF st rc dc]
  have k2: "okeep q s t" using k P by (simp add: spost_def okeep_def)
  have n2: "nstep q (ptr_span out) s t" using simp_step_nstep[OF st] P by (simp add: spost_def)
  have ty: "∀y∈ptr_span out. heap_typing t y = heap_typing s y" using O P by (simp add: spost_def)
  show ?thesis using P k2 n2 ty by (simp add: spost_def)
qed

text ‹The wrapper prefix: ‹add_tmp› holds ‹ac›, otherwise the entry state ‹ss›.›
definition spre :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ sst ⇒ int list ⇒ lifted_globals ⇒ bool" where
  "spre q s ss ac u ≡ sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈) ∧ okeep q s u ∧ simp_step q s u"

lemma spre_init: "sr.simp_rep s q ss ⟹ sdisj q s ⟹ spre q s ss (addtmp (sb ss)) s"
  by (simp add: spre_def okeep_def)

lemma spost_fail:
  fixes out :: "8 word ptr"
  assumes S: "spre q s ss ac u" and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "spost H F R X Z C ss0 s q out (Result 0) (sfailw q u)"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈)" and k: "okeep q s u" and st: "simp_step q s u"
    using S by (simp_all add: spre_def)
  note W = sfailw_rep[OF r]
  have st1: "simp_step q u (sfailw q u)"
    by (rule simp_stepI[OF conjunct1[OF conjunct2[OF conjunct2[OF W]]] q_span_ssfp]) (use W in simp)
  have st2: "simp_step q s (sfailw q u)" by (rule simp_step_trans[OF st st1])
  have n2: "nstep q (ptr_span out) s (sfailw q u)"
    using st2 unfolding nstep_def simp_step_def by (blast intro: lframe_mono)
  note O = out_step[OF st2 rc dc]
  have k2: "okeep q s (sfailw q u)" using k W by (simp add: okeep_def sdisj_def)
  have "sr.SDead (sfailw q u) q" by (rule sr.SDeadI[OF conjunct1[OF W]]) simp
  then show ?thesis using n2 O k2 by (simp add: spost_def)
qed

text ‹A change of ‹add_tmp› only (with fresh bytes ‹B›).›
lemma spre_step:
  assumes S: "spre q s ss ac u"
    and fr: "lframe (int.fp u (ivp (bp q) IAddTmp) ∪ B) u t" and fresh: "fresh_in u (int.fp u (ivp (bp q) IAddTmp)) B"
    and new: "irep t (ivp (bp q) IAddTmp) xs" and nb: "int.blk t (ivp (bp q) IAddTmp) ⊆ int.blk u (ivp (bp q) IAddTmp) ∪ B"
    and ded: "sd_eq (bp q) u t" and sd: "ssded q u t" and kt: "sdisj q t"
  shows "spre q s ss xs t"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈)" and k: "okeep q s u" and st: "simp_step q s u"
    using S by (simp_all add: spre_def)
  note A = addtmp_step[OF r fr fresh new nb ded sd]
  have fa: "int.fp u (ivp (bp q) IAddTmp) ⊆ sr.ssfp u q"
    using cfp_sfp[of u "bp q" "CI IAddTmp"] sr.sfp_ssfp[of u q] by simp
  have sf: "sfresh u (sr.ssfp u q) B" by (rule sfresh_mono[OF fresh_in_sfresh[OF fresh] fa subset_refl])
  have st1: "simp_step q u t" unfolding simp_step_def
    using sf lframe_mono[OF fr] fa A by blast
  have so: "ptr_span (socc q) ⊆ sr.sofp u q" using occ_fp_span[of "socc q" u] occ_fp_sofp[OF r] by blast
  have dA: "(int.fp u (ivp (bp q) IAddTmp) ∪ B) ∩ ptr_span (socc q) = {}"
  proof -
    have "int.fp u (ivp (bp q) IAddTmp) ∩ sr.sofp u q = {}"
      using cfp_sfp[of u "bp q" "CI IAddTmp"] sr.simp_rep_sofp_sfp[OF r] by auto
    moreover have "B ∩ ptr_span (socc q) ⊆ int.fp u (ivp (bp q) IAddTmp)"
      using fresh so sr.simp_rep_typed[OF r] sr.sofp_ssfp[of u q] by (fastforce simp: fresh_in_def)
    ultimately show ?thesis using so by blast
  qed
  have ok: "okeep q s t" by (rule okeep_frame[OF k kt fr dA])
  show ?thesis unfolding spre_def using A ok simp_step_trans[OF st st1] by simp
qed


lemma spre_size0:
  assumes S: "spre q s ss ac u"
  shows "spre q s ss [] (heap_MsIntVec_C_update (λh. h(ivp (bp q) IAddTmp :=
            MsIntVec_C.size_C_update (λ_. 0) (h (ivp (bp q) IAddTmp)))) u)"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  let ?t = "heap_MsIntVec_C_update (λh. h(?v := MsIntVec_C.size_C_update (λ_. 0) (h ?v))) u"
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈)" and k: "okeep q s u" using S by (simp_all add: spre_def)
  have rep: "int.rep u ?v (map word_of_int ac)"
    using solver_rep_ivec_rep[OF sr.simp_rep_base[OF r], of IAddTmp] by simp
  have nr: "int.rep ?t ?v (take 0 (map word_of_int ac)) ∧ int.blk ?t ?v = int.blk u ?v ∧ int.fp ?t ?v = int.fp u ?v"
    by (rule int.rep_truncate[OF rep]) simp_all
  have fr0: "lframe (ptr_span ?v) u ?t" by (rule lframe_heap_MsIntVec_C_upd0) simp
  have fr: "lframe (int.fp u ?v ∪ {}) u ?t" by (rule lframe_mono[OF fr0]) (auto simp: int.fp_def)
  have kt: "sdisj q ?t" using okeep_sdisj[OF k] by (simp add: sdisj_def)
  show ?thesis
    by (rule spre_step[OF S fr _ _ _ _ _ kt]) (use nr in ‹simp_all add: fresh_in_def irep_def irange_def sd_eq_def ssded_def›)
qed

lemma scast_ucast_32: "SCAST(32 signed → 32) w = UCAST(32 signed → 32) w"
  by (rule word_eqI) (auto simp: bit_simps)

lemma spre_push:
  assumes S: "spre q s ss ac u"
  shows "ms_vec_push' (ivp (bp q) IAddTmp) (lit_of l) ∙ u ⦃λr t.
     (r = Result 1 ∧ spre q s ss (ac @ [lit_of l]) t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  let ?v = "ivp (bp q) IAddTmp"
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈)" and k: "okeep q s u" using S by (simp_all add: spre_def)
  note rb = sr.simp_rep_base[OF r]
  have rep: "int.rep u ?v (map word_of_int ac)" and ir: "irange ac"
    using solver_rep_ivec_rep[OF rb, of IAddTmp] by simp_all
  have x': "- (2^31) ≤ lit_of l" "lit_of l < 2^31" using sint_ge[of "x_C l"] sint_lt[of "x_C l"] by simp_all
  note F = runs_to_partial_runs_to_fuse[OF ms_vec_push'_sk[OF sskeep_refl[OF okeep_sdisj[OF k]]]
              ms_vec_push'_spec_sd[OF rep solver_rep_valid[OF rb] solver_rep_ivec_dj[OF rb]]]
  show ?thesis
    apply (rule runs_to_weaken[OF F])
    subgoal for res t
      using spre_step[OF S, where B = "int.blk t ?v" and t = t and xs = "ac @ [lit_of l]"] irange_append1[OF ir x']
      by (auto simp: irep_def ucast_s32_wi sskeep_def scast_ucast_32)
    done
qed

lemma spre_copy:
  assumes S: "spre q s ss ac u" and il: "irep u lp W" and dl: "int.fp u lp ∩ sr.ssfp u q = {}"
  shows "ms_vec_copy' lp (ivp (bp q) IAddTmp) ∙ u ⦃λr t.
     (r = Result 1 ∧ spre q s ss W t) ∨ (r = Result 0 ∧ t = u)⦄"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈)" and k: "okeep q s u" and st: "simp_step q s u"
    using S by (simp_all add: spre_def)
  note F = runs_to_partial_runs_to_fuse[OF runs_to_partial_of_runs_to[OF ev_copy_back_od[OF r il dl]]
             ev_copy_back[OF r sskeep_refl[OF okeep_sdisj[OF k]] il dl]]
  show ?thesis
  proof (rule runs_to_weaken[OF F], goal_cases)
    case (1 res t)
    show ?case
    proof (cases "res = Result 1")
      case False then show ?thesis using 1 by auto
    next
      case True
      then have rt: "sr.simp_rep t q (ss⦇sb := (sb ss)⦇addtmp := W⦈⦈)" and st1: "simp_step q u t"
        and od: "odata t (socc q) = odata u (socc q)" and kk: "sskeep q u t" using 1 by auto
      have ok: "okeep q s t" using k od sskeep_sdisj[OF kk] by (simp add: okeep_def)
      show ?thesis using True rt ok simp_step_trans[OF st st1] by (simp add: spre_def)
    qed
  qed
qed

lemma stail:
  fixes out :: "8 word ptr"
  assumes S: "spre q s ss C u" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "api_simp_add_tmp' q out ∙ u ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
proof -
  have r: "sr.simp_rep u q (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈)" and k: "okeep q s u" and st: "simp_step q s u"
    using S by (simp_all add: spre_def)
  note O = out_step[OF st rc dc]
  have w2': "simp_wf_full2 H F R X Z (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈)"
    using w2 by (simp add: simp_wf_full2_def qnt_def)
  have lent': "∀r∈set (lrn (sb (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈))). scur (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) ⊨c
      clits (sb (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈)) r" using lent by (simp add: scur_def slive_def[abs_def])
  have lel': "∀r∈set (lrn (sb (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈))). ∀l∈set (clits (sb (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈)) r).
      lit_var l ∉ velim (sv (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈))" using lel by (simp add: sv_def selim_def)
  note T = api_simp_add_tmp'_spec[OF r okeep_sdisj[OF k] ed w2' _ _ lent' lel' O[THEN conjunct2, THEN conjunct1]
             O[THEN conjunct2, THEN conjunct2]]
  show ?thesis
    by (rule runs_to_weaken[OF T]) (use d0 nrc spost_pre[OF k st rc dc] in simp_all)
qed


lemma saddtmp_ne:
  assumes r: "sr.simp_rep s q ss" and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
  shows "lp ≠ PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])"
proof
  assume e: "lp = PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])"
  have "ptr_span (ivp (bp q) IAddTmp) ⊆ sr.ssfp s q"
    using cfp_sfp[of s "bp q" "CI IAddTmp"] sr.sfp_ssfp[of s q] by (auto simp: int.fp_def)
  then show False using e dl ptr_span_self[of lp] by (auto simp: int.fp_def)
qed

theorem ms_simp_add_copy'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and il: "irep s lp C" and dl: "int.fp s lp ∩ sr.ssfp s q = {}"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_copy' q lp out ∙ s ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
proof -
  note S0 = spre_init[OF r sd]
  have ne: "lp ≠ PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])" by (rule saddtmp_ne[OF r dl])
  have eq: "ivp (bp q) IAddTmp = PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])" by simp
  have CP: "ms_vec_copy' lp (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) ∙ s ⦃Q⦄"
    if "⋀t. spre q s ss C t ⟹ Q (Result 1) t" "Q (Result 0) s" for Q
    by (rule runs_to_weaken[OF spre_copy[OF S0 il dl, unfolded eq]]) (use that in auto)
  have TL: "api_simp_add_tmp' q out ∙ t ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
    if "spre q s ss C t" for t by (rule stail[OF that ed w2 d0 nrc lent lel rc dc])
  show ?thesis
    unfolding ms_simp_add_copy'_def
    supply CP[runs_to_vcg] ne[simp]
    apply runs_to_vcg
    apply (all ‹(rule sr.simp_rep_valid[OF r])?›)
    apply (all ‹(rule spost_fail[OF S0 rc dc])?›)
    apply (all ‹(rule TL, assumption)?›)
    done
qed


text ‹The caller's literal array, next to a simplifier.›
definition salits_ok :: "lifted_globals ⇒ MsSimpSolver_C ptr ⇒ MsLit_C ptr ⇒ nat ⇒ bool" where
  "salits_ok s q a n ≡ ∀i<n. root_ptr_valid (heap_typing s) (a +⇩p int i) ∧ ptr_span (a +⇩p int i) ∩ sr.ssfp s q = {}"

lemma slits_cell:
  assumes lo: "salits_ok s q a n" and st: "simp_step q s u" and i: "i < n"
  shows "IS_VALID(MsLit_C) u (a +⇩p int i) ∧ heap_MsLit_C u (a +⇩p int i) = heap_MsLit_C s (a +⇩p int i)"
proof -
  have rv: "root_ptr_valid (heap_typing s) (a +⇩p int i)" and dc: "ptr_span (a +⇩p int i) ∩ sr.ssfp s q = {}"
    using lo i by (auto simp: salits_ok_def)
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1) s u"
    using st by (auto simp: simp_step_def)
  have nsb: "typ_uinfo_t TYPE(MsLit_C) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have ok: "∀x∈ptr_span (a +⇩p int i). fst (heap_typing s x) ∧ x ∉ stack_free (heap_typing s)"
    by (rule ev_root_cell_ok[OF rv nsb])
  have dA: "ptr_span (a +⇩p int i) ∩ (sr.ssfp s q ∪ B1) = {}" using ok dc b1(1) by (fastforce simp: sfresh_def)
  have "∀x∈ptr_span (a +⇩p int i). heap_typing u x = heap_typing s x" using lframe_typing_out[OF b1(2)] dA by blast
  then have "root_ptr_valid (heap_typing u) (a +⇩p int i)" by (rule root_ptr_valid_cong[OF rv, rotated])
  moreover have "heap_MsLit_C u (a +⇩p int i) = heap_MsLit_C s (a +⇩p int i)"
    using b1(2) dA by (simp add: lframe_def heaps_agree_def Int_commute)
  ultimately show ?thesis using core.root_ptr_valid_ptr_valid by blast
qed

lemma sfill_spec:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and lo: "salits_ok s q a (unat n)"
  shows "fill' (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) a n ∙ s ⦃λr t.
     (r = Result 1 ∧ spre q s ss (alits_val s a (unat n)) t) ∨ (r = Result 0 ∧ (∃ac. spre q s ss ac t))⦄"
proof -
  note S0 = spre_init[OF r sd]
  have eq: "ivp (bp q) IAddTmp = PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])" by simp
  note Z = spre_size0[OF S0, unfolded eq]
  have eqv: "IS_VALID(MsIntVec_C) s (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C'']))"
    using solver_ivp_valid[OF solver_rep_valid[OF sr.simp_rep_base[OF r]], of IAddTmp] by simp
  have PU: "ms_vec_push' (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) (lit_of l) ∙ u ⦃Q⦄"
    if "spre q s ss ac u" "⋀t. spre q s ss (ac @ [lit_of l]) t ⟹ Q (Result 1) t" "Q (Result 0) u" for u ac l Q
    by (rule runs_to_weaken[OF spre_push[OF that(1), unfolded eq]]) (use that(2,3) in auto)
  show ?thesis
    unfolding fill'_def
    apply runs_to_vcg
     apply (rule eqv)
    apply (rule runs_to_whileLoop_exn'[where
          I="λr u. (∀i. r = Result i ⟶ unat i ≤ unat n ∧ spre q s ss (alits_val s a (unat i)) u) ∧
                   (∀e. r = Exn e ⟶ e = 0 ∧ (∃ac. spre q s ss ac u))" and
          R="measure (λ(i, u). unat n - unat i)"])
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and S: "spre q s ss (alits_val s a (unat i)) u" using P(1) by simp_all
      have st: "simp_step q s u" using S by (simp add: spre_def)
      have lt: "unat i < unat n" using P(2) by (simp add: word_less_nat_alt)
      note C = slits_cell[OF lo st lt]
      have ui: "uint i = int (unat i)" by (rule uint_nat)
      have C': "IS_VALID(MsLit_C) u (a +⇩p uint i)" "heap_MsLit_C u (a +⇩p uint i) = heap_MsLit_C s (a +⇩p int (unat i))"
        using C by (simp_all only: ui)
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unatSuc2[OF less_is_non_zero_p1[OF P(2)]])
      have E: "alits_val s a (unat i) @ [lit_of (heap_MsLit_C u (a +⇩p uint i))] = alits_val s a (unat (i + 1))"
        by (simp only: i1 alits_val_Suc C'(2))
      have M: "unat n - unat (i + 1) < unat n - unat i" using i1 lt by simp
      have L: "unat (i + 1) ≤ unat n" using i1 lt by simp
      show ?thesis
        supply PU[runs_to_vcg]
        apply runs_to_vcg
          apply (rule C'(1))
         apply (rule S)
        using L M E S by auto
    qed
    subgoal premises P for i u
    proof -
      have le: "unat i ≤ unat n" and S: "spre q s ss (alits_val s a (unat i)) u" using P(1) by simp_all
      have "unat n ≤ unat i" using P(2) by (simp add: word_less_nat_alt not_less)
      then have "i = n" using le by (metis le_antisym word_unat.Rep_inject)
      then show ?thesis using S by runs_to_vcg simp
    qed
    subgoal premises P for e u using P by runs_to_vcg auto
     apply simp
    using Z by (simp add: alits_val_def)
qed

theorem ms_simp_add_literals'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and lo: "salits_ok s q a (unat n)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_literals' q a n out ∙ s
           ⦃spost H F R X Z (alits_val s a (unat n)) (ss⦇sb := (sb ss)⦇addtmp := alits_val s a (unat n)⦈⦈) s q out⦄"
proof -
  note S0 = spre_init[OF r sd]
  have FL: "fill' (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) a n ∙ s ⦃Q⦄"
    if "⋀t. spre q s ss (alits_val s a (unat n)) t ⟹ Q (Result 1) t" "⋀t ac. spre q s ss ac t ⟹ Q (Result 0) t" for Q
    by (rule runs_to_weaken[OF sfill_spec[OF r sd lo]]) (use that in auto)
  have TL: "api_simp_add_tmp' q out ∙ t ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
    if "spre q s ss C t" for t C by (rule stail[OF that ed w2 d0 nrc lent lel rc dc])
  have FW: "spost H F R X Z C ss0 s q out (Result 0) (sfailw q t)" if "spre q s ss ac t" for t ac C ss0
    by (rule spost_fail[OF that rc dc])
  have VS: "IS_VALID(MsSimpSolver_C) t q" if "spre q s ss ac t" for t ac
    using that sr.simp_rep_valid by (auto simp: spre_def)
  show ?thesis
    unfolding ms_simp_add_literals'_def
    supply FL[runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule sr.simp_rep_valid[OF r])?›)
    apply (all ‹(rule spost_fail[OF S0 rc dc])?›)
    apply (all ‹(rule TL, assumption)?›)
    apply (all ‹(rule VS, assumption)?›)
    apply (all ‹(rule FW, assumption)?›)
    done
qed

theorem ms_simp_add_empty'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_empty' q out ∙ s ⦃spost H F R X Z [] (ss⦇sb := (sb ss)⦇addtmp := []⦈⦈) s q out⦄"
  unfolding ms_simp_add_empty'_def
  using ms_simp_add_literals'_spec[OF r sd ed w2 d0 nrc lent lel _ rc dc, of NULL 0]
  by (simp add: salits_ok_def alits_val_def)

subsection ‹‹s->base.add_tmp.size = 0› through the simplifier struct›

lemma simp_map_addtmp:
  fixes q :: "MsSimpSolver_C ptr" and g :: "MsIntVec_C ⇒ MsIntVec_C"
  defines "X ≡ λs. base_C_update (add_tmp_C_update g) (heap_MsSimpSolver_C s q)"
  shows "heap_MsSimpSolver_C_map q (λ_. X s) s =
         heap_MsIntVec_C_update (λh. h(ivp (bp q) IAddTmp := g (h (ivp (bp q) IAddTmp))))
           (dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old (X s))) s)"
proof -
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old (X s))) s"
  let ?v = "ivp (bp q) IAddTmp"
  let ?u = "heap_MsIntVec_C_update (λh. h(?v := g (h ?v))) ?s0"
  have d: "ptr_span (seh q) ∩ ptr_span ?v = {}"
    using sfspan_bp_disj[of q SEh] fspan_sub[of "bp q" "CI IAddTmp"] by auto
  have n1: "hh (seh q) ≠ ?v"
    using d hh_span[of "seh q"] ptr_span_self[of "hh (seh q)"] by auto
  have n2: "hi (seh q) ≠ ?v"
    using d hi_span[of "seh q"] ptr_span_self[of "hi (seh q)"] by auto
  have bX: "add_tmp_C_update g (heap_MsSolver_C s (bp q)) = isfld IAddTmp g (heap_MsSolver_C ?s0 (bp q))"
    by simp
  have m: "heap_MsSolver_C_map (bp q) (λ_. add_tmp_C_update g (heap_MsSolver_C s (bp q))) ?s0 = ?u"
    unfolding bX solver_map_ivec by simp
  have b: "base_C (X s) = add_tmp_C_update g (heap_MsSolver_C s (bp q))"
    by (simp add: X_def simp_heap_base)
  have nv: "sivp q f ≠ ?v" for f
  proof
    assume e: "sivp q f = ?v"
    have "ptr_val ?v ∈ ptr_span (bp q)" using fspan_sub[of "bp q" "CI IAddTmp"] ptr_span_self[of ?v] by auto
    moreover have "ptr_val (sivp q f) ∈ sfspan q (SV f)" using ptr_span_self[of "sivp q f"] by simp
    ultimately show False using e sfspan_bp_disj[of q "SV f"] by auto
  qed
  have N: "PTR(MsIntVec_C) &(q→[''frozen_C'']) ≠ ?v" "PTR(MsIntVec_C) &(q→[''eliminated_C'']) ≠ ?v"
    "PTR(MsIntVec_C) &(q→[''touched_C'']) ≠ ?v" "enocc q ≠ ?v"
    "PTR(MsIntVec_C) &(q→[''dirty_occ_C'']) ≠ ?v"
    using nv[of SFrozen] nv[of SElim] nv[of STouched] nv[of SNocc] nv[of SDirty] by simp_all
  have F1: "frozen_C (X s) = heap_MsIntVec_C ?u (PTR(MsIntVec_C) &(q→[''frozen_C'']))"
    using N by (simp add: X_def heap_MsSimpSolver_C_def)
  have F6: "elim_heap_C (X s) = heap_MsHeap_C ?u (seh q)"
    using n1 n2 by (simp add: X_def heap_MsSimpSolver_C_def heap_MsHeap_C_def)
  have F7: "subsumption_C (X s) = heap_MsRefQueue_C ?u (sque q)"
    by (simp add: X_def heap_MsSimpSolver_C_def)
  have F8: "occurs_C (X s) = heap_MsOccurrenceVec_C ?u (socc q)"
    by (simp add: X_def heap_MsSimpSolver_C_def)
  have F9: "elimclauses_C (X s) = heap_MsCRefVec_C ?u (secl q)"
    by (simp add: X_def heap_MsSimpSolver_C_def)
  have F10: "bwdsub_tmpunit_C (X s) = heap_w32 ?u (stu q)"
    by (simp add: X_def heap_MsSimpSolver_C_def)
  have F2: "eliminated_C (X s) = heap_MsIntVec_C ?u (PTR(MsIntVec_C) &(q→[''eliminated_C'']))"
    using N by (simp add: X_def heap_MsSimpSolver_C_def)
  have F3: "touched_C (X s) = heap_MsIntVec_C ?u (PTR(MsIntVec_C) &(q→[''touched_C'']))"
    using N by (simp add: X_def heap_MsSimpSolver_C_def)
  have F4: "n_occ_C (X s) = heap_MsIntVec_C ?u (enocc q)"
    using N by (simp add: X_def heap_MsSimpSolver_C_def)
  have F5: "dirty_occ_C (X s) = heap_MsIntVec_C ?u (PTR(MsIntVec_C) &(q→[''dirty_occ_C'']))"
    using N by (simp add: X_def heap_MsSimpSolver_C_def)
  show ?thesis
    unfolding heap_MsSimpSolver_C_map_def b m F1 F2 F3 F4 F5 F6 F7 F8 F9 F10
    by (simp only: upd_triv upd_triv_w32 heap_MsHeap_C.write_same heap_MsRefQueue_C.write_same heap_MsOccurrenceVec_C.write_same)
qed

lemma spre_ssize0:
  assumes S: "spre q s ss ac u"
  shows "spre q s ss [] (heap_MsSimpSolver_C_map q (λ_. base_C_update (add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)))
            (heap_MsSimpSolver_C u q)) u)"
proof -
  let ?X = "base_C_update (add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0))) (heap_MsSimpSolver_C u q)"
  let ?s0 = "dedicated_heap_MsSimpSolver_C_update (upd_fun q (λold. merge_addressable_fields old ?X)) u"
  let ?ss1 = "ss⦇sb := (sb ss)⦇addtmp := ac⦈⦈"
  have r: "sr.simp_rep u q ?ss1" and k: "okeep q s u" and st: "simp_step q s u" using S by (simp_all add: spre_def)
  have eq: "heap_MsSimpSolver_C_map q (λ_. ?X) u =
      heap_MsIntVec_C_update (λh. h(ivp (bp q) IAddTmp := MsIntVec_C.size_C_update (λa. 0) (h (ivp (bp q) IAddTmp)))) ?s0"
    by (rule simp_map_addtmp)
  have sc0: "simp_scalars (dedicated_heap_MsSimpSolver_C ?s0 q) ?ss1"
  proof -
    have "heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) u) q = ?X"
      by (rule heap_MsSimpSolver_C.read_write_same)
    then have "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) u) q) ?ss1 =
               simp_scalars ?X ?ss1"
      using simp_scalars_heap by metis
    also have "… = simp_scalars (heap_MsSimpSolver_C u q) ?ss1" by (simp add: simp_scalars_def)
    finally have "simp_scalars (dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) u) q) ?ss1"
      using sr.simp_rep_scalars_heap[OF r] by simp
    moreover have "dedicated_heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. ?X) u) q = dedicated_heap_MsSimpSolver_C ?s0 q"
      unfolding eq by simp
    ultimately show ?thesis by simp
  qed
  have r0: "sr.simp_rep ?s0 q ?ss1 ∧ sr.ssfp ?s0 q = sr.ssfp u q"
    by (rule sr.simp_rep_ded_upd[OF r refl sc0 refl _ refl]) simp
  have fr0: "lframe {ptr_val q} u ?s0" by (rule lframe_ded_simp0)
  have st0: "simp_step q u ?s0"
    by (rule simp_stepI[OF fr0]) (use r0 q_span_ssfp[of q u] ptr_span_self[of q] in auto)
  have so: "ptr_val q ∉ ptr_span (socc q)" using sfspan_bp_disj[of q SOcc] ptr_span_self[of "bp q"] bp_val[of q] by auto
  have k0: "okeep q s ?s0" by (rule okeep_frame[OF k _ fr0]) (use okeep_sdisj[OF k] so in ‹simp_all add: sdisj_def›)
  have S0: "spre q s ss ac ?s0" using r0 k0 simp_step_trans[OF st st0] by (simp add: spre_def)
  show ?thesis unfolding eq by (rule spre_size0[OF S0])
qed

lemma spost_fail_ssize0:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and rc: "root_ptr_valid (heap_typing s) out"
    and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "spost H F R X Z C ss0 s q out (Result 0) (heap_MsSimpSolver_C_map q (λ_. base_C_update (failed_C_update (λa. 1))
     (heap_MsSimpSolver_C (heap_MsSimpSolver_C_map q (λ_. base_C_update (add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)))
        (heap_MsSimpSolver_C s q)) s) q)) s)"
proof -
  let ?u = "heap_MsSimpSolver_C_map q (λ_. base_C_update (add_tmp_C_update (MsIntVec_C.size_C_update (λa. 0)))
        (heap_MsSimpSolver_C s q)) s"
  have eq: "heap_MsSimpSolver_C_map q (λ_. base_C_update (failed_C_update (λa. 1)) (heap_MsSimpSolver_C ?u q)) s = sfailw q ?u"
    by simp
  show ?thesis unfolding eq by (rule spost_fail[OF spre_ssize0[OF spre_init[OF r sd]] rc dc])
qed

lemma spre_push_vcg:
  "spre q s ss ac u ⟹ (⋀t. spre q s ss (ac @ [lit_of l]) t ⟹ Q (Result 1) t) ⟹ Q (Result 0) u ⟹
   ms_vec_push' (PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])) (lit_of l) ∙ u ⦃Q⦄"
  using spre_push[of q s ss ac u l] by (auto elim!: runs_to_weaken)

theorem ms_simp_add_unit'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_unit' q l out ∙ s ⦃spost H F R X Z [lit_of l] (ss⦇sb := (sb ss)⦇addtmp := [lit_of l]⦈⦈) s q out⦄"
proof -
  note S0 = spre_init[OF r sd]
  note Z = spre_ssize0[OF S0]
  have TL: "api_simp_add_tmp' q out ∙ t ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
    if "spre q s ss C t" for t C by (rule stail[OF that ed w2 d0 nrc lent lel rc dc])
  have FW: "spost H F R X Z C ss0 s q out (Result 0) (sfailw q t)" if "spre q s ss ac t" for t ac C ss0
    by (rule spost_fail[OF that rc dc])
  have VS: "IS_VALID(MsSimpSolver_C) t q" if "spre q s ss ac t" for t ac
    using that sr.simp_rep_valid by (auto simp: spre_def)
  show ?thesis
    unfolding ms_simp_add_unit'_def
    supply spre_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail[OF S0 rc dc])
    apply (rule Z)
    apply (rule TL, simp)
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail_ssize0[OF r sd rc dc])
    done
qed


theorem ms_simp_add_binary'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_binary' q a b out ∙ s
           ⦃spost H F R X Z [lit_of a, lit_of b] (ss⦇sb := (sb ss)⦇addtmp := [lit_of a, lit_of b]⦈⦈) s q out⦄"
proof -
  note S0 = spre_init[OF r sd]
  note Z = spre_ssize0[OF S0]
  have TL: "api_simp_add_tmp' q out ∙ t ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
    if "spre q s ss C t" for t C by (rule stail[OF that ed w2 d0 nrc lent lel rc dc])
  have FW: "spost H F R X Z C ss0 s q out (Result 0) (sfailw q t)" if "spre q s ss ac t" for t ac C ss0
    by (rule spost_fail[OF that rc dc])
  have VS: "IS_VALID(MsSimpSolver_C) t q" if "spre q s ss ac t" for t ac
    using that sr.simp_rep_valid by (auto simp: spre_def)
  show ?thesis
    unfolding ms_simp_add_binary'_def
    supply spre_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail[OF S0 rc dc])
    apply (rule Z)
    apply assumption
    apply (rule TL, simp)
    apply (rule VS, assumption)
    apply (rule FW, assumption)
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail_ssize0[OF r sd rc dc])
    done
qed

theorem ms_simp_add_ternary'_spec:
  fixes out :: "8 word ptr"
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w2: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and rc: "root_ptr_valid (heap_typing s) out" and dc: "ptr_span out ∩ sr.ssfp s q = {}"
  shows "ms_simp_add_ternary' q a b c out ∙ s
           ⦃spost H F R X Z [lit_of a, lit_of b, lit_of c] (ss⦇sb := (sb ss)⦇addtmp := [lit_of a, lit_of b, lit_of c]⦈⦈) s q out⦄"
proof -
  note S0 = spre_init[OF r sd]
  note Z = spre_ssize0[OF S0]
  have TL: "api_simp_add_tmp' q out ∙ t ⦃spost H F R X Z C (ss⦇sb := (sb ss)⦇addtmp := C⦈⦈) s q out⦄"
    if "spre q s ss C t" for t C by (rule stail[OF that ed w2 d0 nrc lent lel rc dc])
  have FW: "spost H F R X Z C ss0 s q out (Result 0) (sfailw q t)" if "spre q s ss ac t" for t ac C ss0
    by (rule spost_fail[OF that rc dc])
  have VS: "IS_VALID(MsSimpSolver_C) t q" if "spre q s ss ac t" for t ac
    using that sr.simp_rep_valid by (auto simp: spre_def)
  show ?thesis
    unfolding ms_simp_add_ternary'_def
    supply spre_push_vcg[runs_to_vcg]
    apply runs_to_vcg
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail[OF S0 rc dc])
    apply (rule Z)
    apply assumption
    apply assumption
    apply (rule TL, simp)
    apply (rule VS, assumption)
    apply (rule FW, assumption)
    apply (rule VS, assumption)
    apply (rule FW, assumption)
    apply (rule sr.simp_rep_valid[OF r])
    apply (rule spost_fail_ssize0[OF r sd rc dc])
    done
qed


end
