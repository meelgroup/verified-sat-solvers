(* The queue does not hold the dummy unit (isabelle/SIMP_PLAN.md WP6).

   Backward subsumption (core/Simp_Subsume.thy) needs the caller
   precondition  s_tmpunit ss ∉ set (s_queue ss):  a stale dummy unit in the
   queue would be used as a subsumer with an arbitrary literal.  The C only
   inserts bwdsub_tmpunit into the queue inside ms_simp_backward_subsumption
   (c/minisat_simp.c:439) and pops it there; outside that function the queue
   never holds it.  This theory adds the property to simp_wf_full:

     qnt S ≡ s_tmpunit S ∉ set (s_queue S)
     simp_wf_full2 H F R X Z S ≡ simp_wf_full H F R X Z S ∧ qnt S

   and states _full2 corollaries of the committed specs used outside
   backward subsumption:
     ms_simp_init'_full2 (queue empty), ms_simp_new_var'_full2,
     ms_simp_set_frozen'_full2, ms_simp_gather_touched'_full2 (inserted refs
     come from occurrence lists, which avoid X = {s_tmpunit}),
     ms_simp_remove_clause'_full2 / simp_wf_full2_remove (queue unchanged),
     ms_simp_clean_occ'_full2, ms_simp_clean_all_occ'_full2,
     ms_solver_garbage_collect'_full2, ms_solver_check_garbage'_full2 (queue
     and dummy unit renamed by ρ, injective on srefs, which contains both),
     ms_solver_simplify'_full2 (re-run of ms_solver_simplify'_simp2 with a
     collection relation carrying qnt), simp_record_literal'_qnt /
     simp_record_clause'_qnt (queue unchanged).

   Not covered: ms_simp_add_clause'.  SAddClause4.ms_simp_add_clause'_spec
   returns ∃ss' with sacfr/sacoc, which say nothing about s_queue or
   s_tmpunit (the internal state ss⦇sb := cs', s_queue := s_queue ss @ [rr]⦈
   with rr fresh by inp_alloc_ok' is forgotten in sac_abody_spec). *)
theory Simp_Inv2
  imports Simp_Inv SAddClause_Full
begin

section ‹The invariant›

definition qnt :: "sst ⇒ bool" where
  "qnt S ⟷ s_tmpunit S ∉ set (s_queue S)"

definition simp_wf_full2 :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "simp_wf_full2 H F R X Z S ⟷ simp_wf_full H F R X Z S ∧ qnt S"

lemma simp_wf_full2I: "simp_wf_full H F R X Z S ⟹ qnt S ⟹ simp_wf_full2 H F R X Z S"
  by (simp add: simp_wf_full2_def)

lemma simp_wf_full2D: "simp_wf_full2 H F R X Z S ⟹ simp_wf_full H F R X Z S"
  "simp_wf_full2 H F R X Z S ⟹ qnt S" "simp_wf_full2 H F R X Z S ⟹ s_tmpunit S ∉ set (s_queue S)"
  by (simp_all add: simp_wf_full2_def qnt_def)

lemma qnt_cong: "s_tmpunit S' = s_tmpunit S ⟹ s_queue S' = s_queue S ⟹ qnt S' = qnt S"
  by (simp add: qnt_def)

lemma qnt_upd[simp]:
  "qnt (S⦇sb := c⦈) = qnt S" "qnt (S⦇s_ecl := E⦈) = qnt S" "qnt (S⦇s_occ := oc⦈) = qnt S"
  "qnt (S⦇s_occ := oc, s_dirty_occ := d⦈) = qnt S" "qnt (S⦇s_frozen := fr⦈) = qnt S"
  "qnt (S⦇s_eheap := HS, s_eix := IX⦈) = qnt S"
  by (simp_all add: qnt_def)

section ‹‹ms_simp_init››

corollary ms_simp_init'_full2:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧ istep q s t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q) ∧
             simp_wf_full2 (ptr_val core.simp_collect_hook) [] {} {s_tmpunit (ssi q)} {} (ssi q) ∧
             scur (ssi q) = [] ∧ nv (sb (ssi q)) = 0 ∧ s_use_simp (ssi q)) ∨
            (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have qi: "qnt (ssi q)" by (simp add: qnt_def ssi_def)
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_init'_full[OF sd]]) (use qi in ‹auto simp: simp_wf_full2_def›)
qed

section ‹‹ms_simp_new_var››

text ‹The existential result state of ‹ms_simp_new_var'_full› forgets the
  queue, so we go back to ‹ms_simp_new_var'_spec› (via the full corollary's
  argument) and keep the effect.›
corollary ms_simp_new_var'_full2:
  fixes out :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H0 F R X Z ss" and b: "Suc (nv (sb ss)) < (ms_int_max - 1) div 2"
    and sd: "sdisj q s" and sg: "sg ≤ 1" and eb: "e ≤ 1" and ed: "elim_fn_distinct"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and od: "ptr_span (outp out) ∩ sr.ssfp s q = {}"
  shows "ms_simp_new_var' q sg e out ∙ s ⦃λr t. sskeep q s t ∧ nstep q (ptr_span (outp out)) s t ∧
     ((r = Result 1 ∧ heap_w32 t (outp out) = of_nat (nv (sb ss)) ∧
       (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full2 H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
              α (sb ss') = α (sb ss) ∧ s_use_simp ss' = s_use_simp ss)) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have w1: "simp_wf_full H0 F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have ln: "nv_lens (sb ss)" using swfD(1)[OF D(3)] by (simp add: W0_def nv_lens_def)
  have lens': "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ length (s_nocc ss) = 2 * nv (sb ss) ∧
                               length (s_eix ss) ≤ nv (sb ss)"
    using D(8,9,12) by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_new_var'_spec[OF r sd ln sg eb ed lens' ro od]])
     apply simp
    subgoal premises P for res t
    proof -
      have succ: "∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full2 H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
              α (sb ss') = α (sb ss) ∧ s_use_simp ss' = s_use_simp ss"
        if ex: "∃a tc sd H IX HS IX'. new_var_ok (sb ss) (e ≠ 0) tc H IX ∧
              (s_use_simp ss ⟶ mset HS = mset (s_eheap ss) + {#int (nv (sb ss))#} ∧ length IX' ≤ Suc (nv (sb ss))) ∧
              sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd H IX) HS IX')"
      proof -
        obtain a tc sd' H IX HS IX' where nok: "new_var_ok (sb ss) (e ≠ 0) tc H IX"
          and ix: "s_use_simp ss ⟶ length IX' ≤ Suc (nv (sb ss))"
          and rt: "sr.simp_rep t q (simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX) HS IX')"
          using ex by blast
        let ?S = "simp_new_var_eff ss (new_var (sb ss) (sg ≠ 0) (e ≠ 0) a tc sd' H IX) HS IX'"
        have wf: "simp_wf_occ H0 F R X Z ?S" by (rule simp_wf_occ_new_var[OF D(1) b nok])
        have nvS: "nv (sb ?S) = Suc (nv (sb ss))" "α (sb ?S) = α (sb ss)" "s_use_simp ?S = s_use_simp ss"
          by (simp_all add: simp_new_var_eff_def new_var_sel new_var_alpha)
        have ls: "simp_lens ?S"
          using D(8,10) ix by (auto simp: simp_lens_def simp_new_var_eff_def new_var_sel)
        have qS: "qnt ?S" using qn by (simp add: qnt_def simp_new_var_eff_def)
        show ?thesis using rt wf ls nvS qS by (blast intro: simp_wf_fullI simp_wf_full2I)
      qed
      show ?thesis using P succ by blast
    qed
    done
qed

section ‹‹ms_simp_set_frozen››

corollary ms_simp_set_frozen'_full2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H F R X Z ss" and sd: "sdisj q s"
    and vb: "v < 2^31" and ed: "elim_fn_distinct" and fe: "fz ≠ 0 ⟹ nat v ∉ selim ss"
  shows "ms_simp_set_frozen' q v fz ∙ s ⦃λres t. simp_step q s t ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full2 H F R X Z ss' ∧ sb ss' = sb ss ∧
                               s_frozen ss' = (s_frozen ss)[nat v := uint fz] ∧ selim ss' = selim ss ∧
                               s_use_simp ss' = s_use_simp ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have L: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                            nv (sb ss) < 2^31" using D(5,8,9) by simp
  have W: "simp_wf_full2 H F R X Z ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈)"
    if "s_use_simp ss ⟶ length IX ≤ nv (sb ss)" for HS IX
    by (rule simp_wf_full2I[OF simp_wf_fullI[OF simp_wf_occ_frozen[OF D(1) fe]]])
       (use D(2) that qn in ‹auto simp: simp_lens_def sfrz_eff_def›)
  have W0: "simp_wf_full2 H F R X Z (sfrz_eff ss v fz)"
    using W[where HS="s_eheap ss" and IX="s_eix ss"] D(9) by (simp add: sfrz_eff_def)
  have E: "selim ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = selim ss" for HS IX
    by (simp add: sfrz_eff_def selim_def)
  have E0: "selim (sfrz_eff ss v fz) = selim ss" by (simp add: sfrz_eff_def selim_def)
  have B: "sb ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = sb ss" "sb (sfrz_eff ss v fz) = sb ss"
    "s_frozen ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = (s_frozen ss)[nat v := uint fz]"
    "s_frozen (sfrz_eff ss v fz) = (s_frozen ss)[nat v := uint fz]"
    "s_use_simp ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈) = s_use_simp ss"
    "s_use_simp (sfrz_eff ss v fz) = s_use_simp ss" for HS IX
    by (simp_all add: sfrz_eff_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_set_frozen'_spec[OF r sd vb ed L]])
    using W W0 E E0 B by (auto simp: sfailed_def split: if_splits)
qed

section ‹‹ms_simp_gather_touched››

text ‹While simplification is on, ‹X = {s_tmpunit}› and occurrence lists avoid
  ‹X›, so the dummy unit is in no occurrence list; ‹gstep› only appends
  references from (cleaned) occurrence lists.›

definition tno :: "sst ⇒ bool" where
  "tno S ⟷ qnt S ∧ (∀v<length (s_occ S). s_tmpunit S ∉ set (fst (s_occ S ! v)))"

lemma gstep_tno:
  assumes t: "tno S" and v: "v < length (s_occ S)"
  shows "tno (gstep S v)"
proof (cases "s_touched S ! v = 0")
  case True then show ?thesis using t by (simp add: gstep_def)
next
  case False
  let ?C = "clean_occ_eff S v"
  have oc: "∀u<length (s_occ ?C). s_tmpunit S ∉ set (fst (s_occ ?C ! u))"
    using t v by (auto simp: tno_def clean_occ_eff_def nth_list_update)
  have q: "s_tmpunit S ∉ set (gq (omk S) (s_queue S) (fst (s_occ ?C ! v)))"
    using gq_set[of "omk S" "s_queue S" "fst (s_occ ?C ! v)"] t oc v
    by (auto simp: tno_def qnt_def clean_occ_eff_def)
  show ?thesis using False oc q by (simp add: tno_def qnt_def gstep_def clean_occ_eff_def)
qed

lemma foldl_gstep_tno:
  "tno S ⟹ ∀v∈set vs. v < length (s_occ S) ⟹ tno (foldl gstep S vs)"
proof (induct vs arbitrary: S)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  have "tno (gstep S v)" using gstep_tno[OF Cons.prems(1)] Cons.prems(2) by simp
  moreover have "∀u∈set vs. u < length (s_occ (gstep S v))" using Cons.prems(2) by simp
  ultimately show ?case using Cons.hyps by simp
qed

lemma gather_eff_qnt:
  assumes w: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss"
  shows "qnt (gather_eff ss)"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  have Xe: "X = {s_tmpunit ss}" by (rule simp_wfD(4)[OF simp_wf_occD(1)[OF D(1)] u])
  have orf: "occ_refs_ok X (set (lrn (sb ss))) (s_occ ss)" using D(13)[OF u] by (simp add: occ_ext_def)
  have t: "tno ss" using qn orf Xe by (auto simp: tno_def occ_refs_ok_def)
  have lt: "length (s_touched ss) = length (s_occ ss)" using D(10)[OF u] D(12)[OF u] by simp
  have "tno (foldl gstep ss [0..<length (s_touched ss)])" by (rule foldl_gstep_tno[OF t]) (use lt in simp)
  then show ?thesis using qn by (auto simp: gather_eff_def tno_def qnt_def)
qed

corollary ms_simp_gather_touched'_full2:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and w: "simp_wf_full2 H F R X Z ss"
    and u: "s_use_simp ss"
  shows "ms_simp_gather_touched' q ∙ s ⦃λres t. sdisj q t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (gather_eff ss) ∧ simp_wf_full2 H F R X Z (gather_eff ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF ms_simp_gather_touched'_full[OF r sd simp_wf_full2D(1)[OF w] u]])
     (use gather_eff_qnt[OF w u] in ‹auto intro: simp_wf_full2I›)

section ‹‹ms_simp_remove_clause››

lemma rml_qnt: "rml L n ss ss' ⟹ s_queue ss' = s_queue ss ∧ s_tmpunit ss' = s_tmpunit ss"
proof (induct L arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons l L)
  obtain s1 where st: "rml_step l n ss s1" and rs: "rml L n s1 ss'" using Cons.prems by auto
  have "s_queue s1 = s_queue ss ∧ s_tmpunit s1 = s_tmpunit ss"
    using st by (auto simp: rml_step_def Let_def smudge_eff_def split: if_splits)
  then show ?case using Cons.hyps[OF rs] by simp
qed

lemma rml_qnt_eq: "rml L n ss ss1 ⟹ qnt (ss1⦇sb := c⦈) = qnt ss"
  using rml_qnt[of L n ss ss1] by (simp add: qnt_def)

corollary ms_simp_remove_clause'_full2:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full2 H F R X Z ss" and us: "s_use_simp ss" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. rml (clits (sb ss) x) (nv (sb ss)) ss ss1 ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swf H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss) ∧
             simp_lens (ss1⦇sb := remove_eff (sb ss) x⦈) ∧ qnt (ss1⦇sb := remove_eff (sb ss) x⦈))) ∨
     (res = Result 0 ∧ Dead t (bp q)))⦄"
  apply (rule runs_to_weaken[OF ms_simp_remove_clause'_full[OF r k ed simp_wf_full2D(1)[OF w] us xc xR lk]])
   apply assumption
  using simp_wf_full2D(2)[OF w] by (fastforce dest: rml_qnt simp: qnt_def)

lemma simp_wf_full2_remove:
  assumes w: "simp_wf_full2 H F R X Z ss" and us: "s_use_simp ss"
    and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1"
    and w': "swf H (insert x R) X Z (remove_eff (sb ss) x)"
    and sub: "∃D∈set (scur (ss1⦇sb := remove_eff (sb ss) x⦈)). set D ⊆ set (clits (sb ss) x)"
  shows "simp_wf_full2 H F (insert x R) X Z (ss1⦇sb := remove_eff (sb ss) x⦈)"
  using simp_wf_full_remove[OF simp_wf_full2D(1)[OF w] us xc xR rm w' sub] rml_qnt_eq[OF rm]
    simp_wf_full2D(2)[OF w] by (simp add: simp_wf_full2_def)

section ‹‹ms_simp_clean_occ›, ‹ms_simp_clean_all_occ››

corollary ms_simp_clean_occ'_full2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss" and vb: "v < 2^31"
  shows "ms_simp_clean_occ' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss)
           then res = Result 1 ∧ sr.simp_rep t q (clean_occ_eff ss (nat v)) ∧
                simp_wf_full2 H F R X Z (clean_occ_eff ss (nat v)) ∧ simp_step q s t
           else res = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_occ'_full[OF r simp_wf_full2D(1)[OF w] u vb]])
  using simp_wf_full2D(2)[OF w] by (auto simp: simp_wf_full2_def clean_occ_eff_def split: if_splits)

corollary ms_simp_clean_all_occ'_full2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss"
  shows "ms_simp_clean_all_occ' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (occ_clean_all_eff ss) ∧
                simp_wf_full2 H F R X Z (occ_clean_all_eff ss) ∧ simp_step q s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_all_occ'_full[OF r simp_wf_full2D(1)[OF w] u]])
  using simp_wf_full2D(2)[OF w] by (auto simp: simp_wf_full2_def occ_clean_all_eff_def split: if_splits)

section ‹‹simp_record_literal›, ‹simp_record_clause››

text ‹Both only append to ‹elimclauses›.›
corollary simp_record_literal'_qnt:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and l: "simp_lens ss" and qn: "qnt ss"
  shows "simp_record_literal' q lt ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ 0 ≤ lit_of lt ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of lt)⦈) ∧
       simp_lens (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of lt)⦈) ∧ qnt (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of lt)⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF simp_record_literal'_lens[OF r sd l]]) (use qn in auto)

corollary simp_record_clause'_qnt:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and wf: "arena_wf' (ar (sb ss))" and l: "simp_lens ss"
    and qn: "qnt ss"
  shows "simp_record_clause' q var x ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ x ∈ arefs (ar (sb ss)) ∧ (∀l∈set (c_lits (cl (sb ss) x)). 0 ≤ l) ∧
        (∃k<length (c_lits (cl (sb ss) x)). c_lits (cl (sb ss) x) ! k div 2 = var) ∧ 0 ≤ var ∧
        length (c_lits (cl (sb ss) x)) ≤ 0xFFFFFFFF ∧
        sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈) ∧
        simp_lens (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈) ∧
        qnt (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF simp_record_clause'_lens[OF r sd wf l]]) (use qn in auto)

section ‹Garbage collection in simplifier mode›

text ‹‹ρ› is injective on ‹srefs›, which contains the queue and the dummy
  unit (‹relinvX›); ‹SGC4.ms_simp_garbage_collect'_wf› forgets ‹ρ›, so we
  re-run its argument keeping ‹qnt›.›

lemma sgc_res_qnt:
  assumes I: "relinvX A (srefs (cleanup_eff ss) ∪ D) ρ T" and qn: "qnt ss"
  shows "qnt (sgc_res ss ρ T)"
proof -
  have inj: "inj_on ρ (srefs (cleanup_eff ss) ∪ D)" using I by (simp add: relinvX_def)
  have e: "s_queue (cleanup_eff ss) = s_queue ss" "s_tmpunit (cleanup_eff ss) = s_tmpunit ss"
    by (simp_all add: cleanup_eff_def occ_clean_all_eff_def)
  have tu: "s_tmpunit ss ∈ srefs (cleanup_eff ss) ∪ D" using e by (simp add: srefs_def)
  have qs: "set (s_queue ss) ⊆ srefs (cleanup_eff ss) ∪ D" using e by (auto simp: srefs_def)
  have "ρ (s_tmpunit ss) ∉ ρ ` set (s_queue ss)"
    using inj_on_image_mem_iff[OF inj tu qs] qn by (simp add: qnt_def)
  then show ?thesis by (simp add: qnt_def)
qed

theorem ms_simp_garbage_collect'_wf2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s" and qn: "qnt ss"
  shows "ms_simp_garbage_collect' q ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss ∧
        qnt (sgc_res ss ρ T))))⦄"
proof -
  let ?ss1 = "cleanup_eff ss" let ?x = "a_xfield (ar (sb ss))"
  note D = simp_wf_occD[OF w]
  have sw: "swf H R X Z ((sb ss)⦇ar := (ar (sb ss))⦇a_xfield := ?x⦈⦈)" using D(2) by simp
  have ok: "ca_ok ss" by (rule simp_wf_occ_ca_ok[OF w on nf])
  note sa = simp_wf_occ_srefs_cleanup[OF w on]
  note C = simp_wf_occ_cleanup[OF w]
  have ar1: "ar (sb ?ss1) = ar (sb ss)" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have c0: "(sb ?ss1)⦇ar := (ar (sb ss))⦇a_xfield := ?x⦈⦈ = sb ?ss1" using ar1 by simp
  have on1: "s_use_simp ?ss1" using on by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  have tu1: "s_tmpunit ?ss1 = s_tmpunit ss" by (simp add: cleanup_eff_def occ_clean_all_eff_def)
  note GC = ms_simp_garbage_collect'_on_fr[OF r on nf sd ok sw sa, unfolded c0]
  have post: "∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
      simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss ∧
      qnt (sgc_res ss ρ T)"
    if rt: "sr.simp_rep t q ((srn ?ss1 ρ)⦇sb := gc_reloc (clean_all_eff (sb ?ss1)) ρ T⦈)"
      and I: "relinvX ((ar (sb ?ss1))⦇a_xfield := ?x⦈) (srefs ?ss1 ∪ db_refs (sb ?ss1)) ρ T"
      and xT: "a_xfield T = ?x" for t ρ T
  proof -
    have I': "relinvX (ar (sb ?ss1)) (srefs ?ss1 ∪ db_refs (sb ?ss1)) ρ T" using I ar1 by simp
    have xT': "a_xfield T = a_xfield (ar (sb ?ss1))" using xT ar1 by simp
    note G = simp_wf_occ_gc_reloc[OF C(1) on1 C(3) I' xT', unfolded sgc_res_eq tu1]
    have sv: "sv (sgc_res ss ρ T) = sv ss" using G(2) C(2) by simp
    have st: "s_tmpunit (sgc_res ss ρ T) = ρ (s_tmpunit ss)" by (simp add: sgc_res_def)
    have qq: "qnt (sgc_res ss ρ T)" by (rule sgc_res_qnt[OF I' qn])
    show ?thesis using rt[unfolded sgc_res_eq] G(1) sv st qq by metis
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF GC])
    apply (elim conjE disjE exE)
    subgoal by blast
    subgoal for res t ρ T using post[of t ρ T] by blast
    done
qed

corollary ms_solver_garbage_collect'_full2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H F R X Z ss" and on: "s_use_simp ss"
    and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_full2 H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss)))⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_garbage_collect'_hook[OF r D(4) h hn
            ms_simp_garbage_collect'_wf2[OF r D(1) on D(4) sd qn]]])
    using sgc_res_lens[OF D(2)] by (blast intro: simp_wf_fullI simp_wf_full2I)
qed

theorem ms_solver_check_garbage'_wf2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and on: "s_use_simp ss"
    and nf: "¬ failed (sb ss)" and sd: "sdisj q s" and qn: "qnt ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss ∧
        qnt (sgc_res ss ρ T)))))⦄"
proof (rule ms_solver_check_garbage'_hook[OF r nf h hn])
  show "ms_simp_garbage_collect' q ∙ s ⦃λres t. (res = Result 0 ∨ res = Result 1) ∧ sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss ∧
        qnt (sgc_res ss ρ T)))))⦄"
    by (rule runs_to_weaken[OF ms_simp_garbage_collect'_wf2[OF r w on nf sd qn]]) auto
  show "solver_fail' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss ∧
        qnt (sgc_res ss ρ T)))))⦄"
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF sskeep_refl[OF sd]] solver_fail'_sfailed[OF r]]]) (auto simp: sfailed_def)
qed (use sskeep_refl[OF sd] in simp)

corollary ms_solver_check_garbage'_full2:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full2 H F R X Z ss" and on: "s_use_simp ss"
    and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_full2 H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  note D = simp_wf_fullD[OF w1]
  show ?thesis
    apply (rule runs_to_weaken[OF ms_solver_check_garbage'_wf2[OF r D(1) on D(4) sd qn h hn]])
    using sgc_res_lens[OF D(2)] by (blast intro: simp_wf_fullI simp_wf_full2I)
qed

section ‹‹ms_solver_simplify› in simplifier mode›

definition GPf2 :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "GPf2 H F R X Z ss1 ⟷ GPf H F R X Z ss1 ∧ qnt ss1"

definition GQf2 :: "64 word ⇒ formula ⇒ sst ⇒ sst ⇒ bool" where
  "GQf2 H F ss1 ss2 ⟷ GQf H F ss1 ss2 ∧ (qnt ss1 ⟶ qnt ss2)"

lemma GQf2_W0: "GQf2 H F ss1 ss2 ⟹ W0 (sb ss2)"
  unfolding GQf2_def using GQf_W0 by blast

lemma cg_hyp_full2: "cg_hyp q (GPf2 H F R X Z) (GQf2 H F)"
  unfolding cg_hyp_def
proof (intro allI impI)
  fix u ss1 fr assume r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and g: "GPf2 H F R X Z ss1"
  have G: "simp_wf_occ H F R X Z ss1" "s_use_simp ss1" "¬ failed (sb ss1)"
    "coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ss1)) ≠ 0"
    "simp_lens ss1" "qnt ss1"
    using g unfolding GPf2_def GPf_def GPw_def by blast+
  show "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQf2 H F ss1 ss2)))⦄"
  proof (rule runs_to_weaken[OF ms_solver_check_garbage'_wf2[OF r G(1) G(2) G(3) sd G(7) G(4) G(5)]])
    fix res t
    assume a: "sskeep q u t ∧ simp_step q u t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss1 u t)) ∨
      (res = Result 1 ∧ (t = u ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss1 ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T) ∧ sv (sgc_res ss1 ρ T) = sv ss1 ∧
        qnt (sgc_res ss1 ρ T)))))"
    have dd: "Dead t (bp q)" if "sfailed q ss1 u t"
    proof -
      have "sr.simp_rep t q (sfail ss1)" using that by (simp add: sfailed_def)
      then show ?thesis using DeadI[OF sr.simp_rep_base] by simp
    qed
    have g1: "GQf2 H F ss1 ss1" using G(1,2) by (auto simp: GQf2_def GQf_def GQw_def)
    have g2: "GQf2 H F ss1 (sgc_res ss1 ρ T)"
      if "simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T)" "sv (sgc_res ss1 ρ T) = sv ss1"
        "qnt (sgc_res ss1 ρ T)" for ρ T Z'
      using that G(2) sgc_res_lens[OF _ that(2)] by (auto simp: GQf2_def GQf_def GQw_def sgc_res_def)
    show "sskeep q u t ∧ simp_step q u t ∧
         ((res = Result 0 ∧ Dead t (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep t q ss2 ∧ GQf2 H F ss1 ss2)))"
      using a dd g1 g2 r by blast
  qed
qed

definition ssimp_res_full2 :: "64 word ⇒ formula ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssimp_res_full2 H F ss q out r t ≡
     (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
        (∃c. sr.simp_rep t q (ss⦇sb := c⦈) ∧ ¬ ok c ∧ nv c = nv (sb ss))) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃ss' R' X' Z'. sr.simp_rep t q ss' ∧ simp_wf_full2 H F R' X' Z' ss' ∧ s_use_simp ss' ∧
                        nv (sb ss') = nv (sb ss)))"

theorem ms_solver_simplify'_full2:
  assumes r: "sr.simp_rep s q ss" and wF: "simp_wf_full2 H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and nrs: "¬ remove_satisfied (cfg (sb ss))" and le: "lent ss"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_res_full2 H F ss q out r t⦄"
proof -
  have w: "simp_wf_occ H F R X Z ss" and ls: "simp_lens ss" and qn: "qnt ss"
    using wF by (simp_all add: simp_wf_full2_def simp_wf_full_def)
  note xf = spg_xf_holds[of H R X Z]
  have sw: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have si: "simp_inv F ss" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  have rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" using nrs by simp
  have pnv: "nv c1 = nv (sb ss)" if "spg_post H R X Z (sb ss) c1 cr" for c1 cr
    using spg_postD(1)[OF that] by (simp add: prel_def)
  have GPI: "GPf2 H F R X Z (ss⦇sb := simp_removed c1⦈)"
    if okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" and pp: "spg_post H R X Z (sb ss) c1 cref_undef" for c1
  proof -
    have w1: "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)" by (rule spg_removed_simp_wf[OF w d0 okS le xf nrs pp])
    have nf: "¬ failed (simp_removed c1)"
      using swfD(1)[OF simp_wf_occD(2)[OF w1]] by (simp add: W0_def)
    have hk: "hooks (simp_removed c1) = hooks (sb ss)" using spg_postD(1)[OF pp] by (simp add: prel_def)
    have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF pp] by (simp add: simp_lens_sb)
    show ?thesis using w1 u nf hk h hn l1 qn by (simp add: GPf2_def GPf_def GPw_def)
  qed
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_simplify'_simp2[OF cg_hyp_full2 GQf2_W0 r sw rsR sd lo vo GPI]])
    fix res t
    assume a: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_post H R X Z (GQf2 H F) ss q out res t ∧ sentry ss q out res t"
    have P: "ssimp_post H R X Z (GQf2 H F) ss q out res t" and E: "sentry ss q out res t" using a by simp_all
    have nok: "¬ satisfiable F" if "¬ ok (sb ss)" using si that by (simp add: simp_inv_def)
    have "ssimp_res_full2 H F ss q out res t"
      using P unfolding ssimp_post_def
    proof (elim disjE conjE exE)
      assume "res = Result 0" "Dead t (bp q)"
      then show ?thesis by (simp add: ssimp_res_full2_def)
    next
      assume a2: "res = Result 1" "¬ ok (sb ss)" "sr.simp_rep t q ss" "heap_w8 t out = 0"
      have "sr.simp_rep t q (ss⦇sb := sb ss⦈)" using a2(3) by simp
      then show ?thesis using a2 nok unfolding ssimp_res_full2_def by blast
    next
      fix c1 cr qc
      assume a3: "res = Result 1" "heap_w8 t out = 0" "spg_post H R X Z (sb ss) c1 cr" "SCM H R X Z c1 cr qc"
        "sr.simp_rep t q (ss⦇sb := c1⦇ok := False⦈⦈)"
      have "¬ satisfiable F"
      proof (cases "ok (sb ss)")
        case True
        then have d0: "tlim (sb ss) = []" using E a3(1) by (auto simp: sentry_def)
        have li0: "linv F (sv ss)" using si True by (simp add: simp_inv_def)
        show ?thesis by (rule spg_linv(2)[OF a3(3) sw d0 True li0 le SCM_ne_undef[OF a3(4)]])
      next
        case False then show ?thesis by (rule nok)
      qed
      then show ?thesis using a3 pnv[OF a3(3)] unfolding ssimp_res_full2_def by fastforce
    next
      fix c1
      assume a4: "res = Result 1" "heap_w8 t out = 1" "spg_post H R X Z (sb ss) c1 cref_undef"
        "sr.simp_rep t q (ss⦇sb := c1⦈)"
      have okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" using E a4(1,2) by (auto simp: sentry_def)
      have "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)" by (rule spg_simp_wf[OF w d0 okS le xf a4(3)])
      moreover have "simp_lens (ss⦇sb := c1⦈)" using ls pnv[OF a4(3)] by (simp add: simp_lens_sb)
      moreover have "qnt (ss⦇sb := c1⦈)" using qn by simp
      ultimately show ?thesis using a4 u pnv[OF a4(3)] unfolding ssimp_res_full2_def
        by (fastforce intro: simp_wf_fullI simp_wf_full2I)
    next
      fix c1
      assume a5: "spg_post H R X Z (sb ss) c1 cref_undef" "stail_post (GQf2 H F) (ss⦇sb := simp_removed c1⦈) q out res t"
      have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF a5(1)] by (simp add: simp_lens_sb)
      have q1: "qnt (ss⦇sb := simp_removed c1⦈)" using qn by simp
      show ?thesis using a5(2) unfolding stail_post_def
      proof (elim disjE conjE exE)
        assume "res = Result 0" "Dead t (bp q)"
        then show ?thesis by (simp add: ssimp_res_full2_def)
      next
        fix ss2 HH IX
        assume b: "res = Result 1" "heap_w8 t out = 1" "GQf2 H F (ss⦇sb := simp_removed c1⦈) ss2" "rebuild_ok (sb ss2) HH IX"
          "sr.simp_rep t q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
        obtain R' X' Z' where w2: "simp_wf_occ H F R' X' Z' ss2" and u2: "s_use_simp ss2"
          and sv2: "sv ss2 = sv (ss⦇sb := simp_removed c1⦈)" and l2: "simp_lens ss2" and q2: "qnt ss2"
          using b(3) l1 q1 by (auto simp: GQf2_def GQf_def GQw_def)
        let ?S = "ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈"
        have n2: "nv (sb ss2) = nv (sb ss)" using simp_lens_sv[OF sv2] pnv[OF a5(1)] by simp
        have nS: "nv (sb ?S) = nv (sb ss2)" by (simp add: simpdb_upd_def)
        have "simp_wf_occ H F R' X' Z' ?S" by (rule simp_wf_occ_tail[OF w2 b(4)])
        moreover have "simp_lens ?S" using l2 nS by (simp add: simp_lens_sb)
        moreover have "qnt ?S" using q2 by simp
        ultimately show ?thesis using b u2 n2 nS unfolding ssimp_res_full2_def
          by (fastforce intro: simp_wf_fullI simp_wf_full2I)
      qed
    qed
    then show "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_res_full2 H F ss q out res t" using a by simp
  qed
qed

end
