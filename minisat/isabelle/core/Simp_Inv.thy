(* The full simplifier-phase invariant for composition in the client theorem
   (isabelle/SIMP_PLAN.md WP6).

   simp_wf_full H F R X Z S = simp_wf_occ H F R X Z S ∧ simp_lens S, where
   simp_lens S says that, while simplification is on, the per-variable
   vectors that ms_simp_new_var grows (c/minisat_simp.c:77-95) have their
   C lengths:
     |n_occ| = 2·nv (two pushes per variable),
     |touched| = nv,
     |elim_heap.indices| ≤ nv (the heap index vector grows on insert only),
   and |occurs| = nv is already part of occ_inv.  frozen/eliminated have
   exactly nv entries in every phase (slen_ok, part of simp_wf_occ), and
   nv < 2^31 follows from W0 (swf).

   Deliberately NOT part of the invariant: "s_ntouched ≠ 0 ⟶ s_use_simp".
   The turn-off branch of ms_simp_eliminate (minisat_simp.c:891-898) clears
   touched and sets use_simplification := false without resetting n_touched,
   and it is reached with n_touched > 0 when the elimination loop ends with
   CLEANUP (interrupt).  ms_simp_gather_touched is only called while
   use_simplification holds (simp_eliminate_round, under the early return at
   minisat_simp.c:882), so its corollary below takes s_use_simp instead.

   Contents: the definition, the facts the committed C specs take as side
   premises (simp_wf_fullD), and corollaries of the committed specs with
   simp_wf_full in and out:
     ms_simp_init'_full, ms_simp_new_var'_full, ms_simp_set_frozen'_full,
     ms_simp_gather_touched'_full, ms_simp_remove_clause'_full (with
     simp_wf_full_remove), ms_simp_clean_occ'_full,
     ms_simp_clean_all_occ'_full, ms_solver_garbage_collect'_full,
     ms_solver_check_garbage'_full, ms_solver_simplify'_full,
     simp_record_literal'_lens / simp_record_clause'_lens. *)
theory Simp_Inv
  imports SInit Simp_Lifecycle Simp_Gather SMaintain2
begin

section ‹The invariant›

definition simp_lens :: "sst ⇒ bool" where
  "simp_lens S ⟷ (s_use_simp S ⟶
     length (s_nocc S) = 2 * nv (sb S) ∧ length (s_eix S) ≤ nv (sb S) ∧
     length (s_touched S) = nv (sb S))"

definition simp_wf_full :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "simp_wf_full H F R X Z S ⟷ simp_wf_occ H F R X Z S ∧ simp_lens S"

lemma simp_wf_fullI: "simp_wf_occ H F R X Z S ⟹ simp_lens S ⟹ simp_wf_full H F R X Z S"
  by (simp add: simp_wf_full_def)

lemma simp_wf_full_nv: "simp_wf_full H F R X Z S ⟹ nv (sb S) < 2^31"
  unfolding simp_wf_full_def
  using swfD(1)[OF simp_wf_occD(2)] by (fastforce simp: W0_def ms_int_max_def)

lemma simp_wf_fullD:
  assumes w: "simp_wf_full H F R X Z S"
  shows "simp_wf_occ H F R X Z S" "simp_lens S" "swf H R X Z (sb S)" "¬ failed (sb S)"
    "nv (sb S) < 2^31" "length (s_frozen S) = nv (sb S)" "length (s_elim S) = nv (sb S)"
    "s_use_simp S ⟹ length (s_nocc S) = 2 * nv (sb S)"
    "s_use_simp S ⟹ length (s_eix S) ≤ nv (sb S)"
    "s_use_simp S ⟹ length (s_touched S) = nv (sb S)"
    "s_use_simp S ⟹ length (s_touched S) < 2^31"
    "s_use_simp S ⟹ length (s_occ S) = nv (sb S)"
    "s_use_simp S ⟹ occ_ext X S"
proof -
  have o: "simp_wf_occ H F R X Z S" and l: "simp_lens S" using w by (simp_all add: simp_wf_full_def)
  have nb: "nv (sb S) < 2^31" by (rule simp_wf_full_nv[OF w])
  show "simp_wf_occ H F R X Z S" "simp_lens S" "nv (sb S) < 2^31" by fact+
  show "swf H R X Z (sb S)" by (rule simp_wf_occD(2)[OF o])
  show "¬ failed (sb S)" using swfD(1)[OF simp_wf_occD(2)[OF o]] by (simp add: W0_def)
  show "length (s_frozen S) = nv (sb S)" "length (s_elim S) = nv (sb S)"
    using simp_wf_occD(5)[OF o] by (simp_all add: slen_ok_def)
  show "s_use_simp S ⟹ length (s_nocc S) = 2 * nv (sb S)" "s_use_simp S ⟹ length (s_eix S) ≤ nv (sb S)"
    "s_use_simp S ⟹ length (s_touched S) = nv (sb S)" using l by (simp_all add: simp_lens_def)
  show "s_use_simp S ⟹ length (s_touched S) < 2^31" using l nb by (simp add: simp_lens_def)
  show "s_use_simp S ⟹ length (s_occ S) = nv (sb S)"
    using simp_wf_occD(4)[OF o] by (simp add: occ_inv_def occ_ok_def)
  show "s_use_simp S ⟹ occ_ext X S" by (rule simp_wf_occD(3)[OF o])
qed

text ‹A step that keeps the base's variable count, the phase flag and the three
  vectors' lengths keeps ‹simp_lens›.›
lemma simp_lens_cong:
  assumes "simp_lens S" "nv (sb S') = nv (sb S)" "s_use_simp S' = s_use_simp S"
    "length (s_nocc S') = length (s_nocc S)" "length (s_eix S') ≤ length (s_eix S) ∨ length (s_eix S') ≤ nv (sb S)"
    "length (s_touched S') = length (s_touched S)"
  shows "simp_lens S'"
  using assms by (auto simp: simp_lens_def)

section ‹‹ms_simp_init››

lemma simp_lens_ssi: "simp_lens (ssi q)"
  by (simp add: simp_lens_def ssi_def csi_def csw_def cs_init_def)

corollary ms_simp_init'_full:
  assumes sd: "sdisj q s"
  shows "ms_simp_init' q ∙ s ⦃λr t. sdisj q t ∧ istep q s t ∧
           ((r = Result 1 ∧ sr.simp_rep t q (ssi q) ∧
             simp_wf_full (ptr_val core.simp_collect_hook) [] {} {s_tmpunit (ssi q)} {} (ssi q) ∧
             scur (ssi q) = [] ∧ nv (sb (ssi q)) = 0 ∧ s_use_simp (ssi q)) ∨
            (r = Result 0 ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF ms_simp_init'_wf_fr[OF sd]]) (auto simp: simp_wf_full_def simp_lens_ssi)

section ‹‹ms_simp_new_var››

text ‹The bound ‹Suc nv < (ms_int_max - 1) div 2› (= 2^30 - 1) on the number
  of variables stays a premise: it is the caller's contract (the C fails
  through ‹ms_solver_new_var› only by allocation, not on this bound).›
corollary ms_simp_new_var'_full:
  fixes out :: "32 signed word ptr"
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H0 F R X Z ss" and b: "Suc (nv (sb ss)) < (ms_int_max - 1) div 2"
    and sd: "sdisj q s" and sg: "sg ≤ 1" and eb: "e ≤ 1" and ed: "elim_fn_distinct"
    and ro: "root_ptr_valid (heap_typing s) (outp out)" and od: "ptr_span (outp out) ∩ sr.ssfp s q = {}"
  shows "ms_simp_new_var' q sg e out ∙ s ⦃λr t. sskeep q s t ∧ nstep q (ptr_span (outp out)) s t ∧
     ((r = Result 1 ∧ heap_w32 t (outp out) = of_nat (nv (sb ss)) ∧
       (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
              α (sb ss') = α (sb ss) ∧ s_use_simp ss' = s_use_simp ss)) ∨
      (r = Result 0 ∧ sr.SDead t q))⦄"
proof -
  note D = simp_wf_fullD[OF w]
  have ln: "nv_lens (sb ss)" using swfD(1)[OF D(3)] by (simp add: W0_def nv_lens_def)
  have lens': "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ length (s_nocc ss) = 2 * nv (sb ss) ∧
                               length (s_eix ss) ≤ nv (sb ss)"
    using D(8,9,12) by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_new_var'_spec[OF r sd ln sg eb ed lens' ro od]])
     apply simp
    subgoal premises P for res t
    proof -
      have succ: "∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full H0 F R X Z ss' ∧ nv (sb ss') = Suc (nv (sb ss)) ∧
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
        show ?thesis using rt wf ls nvS by (blast intro: simp_wf_fullI)
      qed
      show ?thesis using P succ by blast
    qed
    done
qed

section ‹‹ms_simp_set_frozen››

corollary ms_simp_set_frozen'_full:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H F R X Z ss" and sd: "sdisj q s"
    and vb: "v < 2^31" and ed: "elim_fn_distinct" and fe: "fz ≠ 0 ⟹ nat v ∉ selim ss"
  shows "ms_simp_set_frozen' q v fz ∙ s ⦃λres t. simp_step q s t ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full H F R X Z ss' ∧ sb ss' = sb ss ∧
                               s_frozen ss' = (s_frozen ss)[nat v := uint fz] ∧ selim ss' = selim ss ∧
                               s_use_simp ss' = s_use_simp ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  note D = simp_wf_fullD[OF w]
  have L: "s_use_simp ss ⟹ length (s_nocc ss) = 2 * nv (sb ss) ∧ length (s_eix ss) ≤ nv (sb ss) ∧
                            nv (sb ss) < 2^31" using D(5,8,9) by simp
  have W: "simp_wf_full H F R X Z ((sfrz_eff ss v fz)⦇s_eheap := HS, s_eix := IX⦈)"
    if "s_use_simp ss ⟶ length IX ≤ nv (sb ss)" for HS IX
    by (rule simp_wf_fullI[OF simp_wf_occ_frozen[OF D(1) fe]])
       (use D(2) that in ‹auto simp: simp_lens_def sfrz_eff_def›)
  have W0: "simp_wf_full H F R X Z (sfrz_eff ss v fz)"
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

lemma foldl_gstep_lens:
  "s_nocc (foldl gstep S vs) = s_nocc S" "s_eix (foldl gstep S vs) = s_eix S"
  by (induct vs arbitrary: S) (simp_all add: gstep_def clean_occ_eff_def)

lemma gather_eff_lens: "simp_lens S ⟹ simp_lens (gather_eff S)"
  by (simp add: simp_lens_def gather_eff_def foldl_gstep_lens)

lemma gather_eff_sel: "sb (gather_eff S) = sb S" "s_use_simp (gather_eff S) = s_use_simp S"
  by (simp_all add: gather_eff_def)

text ‹Called only while simplification is on (see the header).›
corollary ms_simp_gather_touched'_full:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and w: "simp_wf_full H F R X Z ss"
    and u: "s_use_simp ss"
  shows "ms_simp_gather_touched' q ∙ s ⦃λres t. sdisj q t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ sr.simp_rep t q (gather_eff ss) ∧ simp_wf_full H F R X Z (gather_eff ss)) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
  apply (rule runs_to_weaken[OF ms_simp_gather_touched'_spec[OF r sd simp_wf_fullD(1)[OF w] _ simp_wf_fullD(11)[OF w u]]])
  subgoal using u .
  subgoal using gather_eff_lens[OF simp_wf_fullD(2)[OF w]] by (auto intro: simp_wf_fullI)
  done

section ‹Base replacement, ‹elimclauses›, occurrence-only steps›

lemma simp_lens_sb: "nv c = nv (sb S) ⟹ simp_lens (S⦇sb := c⦈) = simp_lens S"
  by (simp add: simp_lens_def)

lemma simp_lens_ecl[simp]: "simp_lens (S⦇s_ecl := E⦈) = simp_lens S"
  by (simp add: simp_lens_def)

lemma simp_lens_occ[simp]: "simp_lens (S⦇s_occ := oc⦈) = simp_lens S"
  "simp_lens (S⦇s_occ := oc, s_dirty_occ := d⦈) = simp_lens S"
  by (simp_all add: simp_lens_def)

lemma simp_lens_sv: "sv S' = sv S ⟹ nv (sb S') = nv (sb S)"
  by (metis sview.select_convs(6) sv_def)

section ‹‹ms_simp_remove_clause››

lemma rml_lens:
  "rml L n ss ss' ⟹ length (s_nocc ss') = length (s_nocc ss) ∧ s_touched ss' = s_touched ss ∧
     s_use_simp ss' = s_use_simp ss ∧ sb ss' = sb ss ∧ (length (s_eix ss) ≤ n ⟶ length (s_eix ss') ≤ n)"
proof (induct L arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons l L)
  obtain s1 where st: "rml_step l n ss s1" and rs: "rml L n s1 ss'" using Cons.prems by auto
  have "length (s_nocc s1) = length (s_nocc ss) ∧ s_touched s1 = s_touched ss ∧
     s_use_simp s1 = s_use_simp ss ∧ sb s1 = sb ss ∧ length (s_eix s1) ≤ n"
    using st by (auto simp: rml_step_def Let_def smudge_eff_def split: if_splits)
  then show ?case using Cons.hyps[OF rs] by simp
qed

lemma rml_simp_lens:
  assumes rm: "rml L (nv (sb ss)) ss ss1" and l: "simp_lens ss"
  shows "simp_lens (ss1⦇sb := remove_eff (sb ss) x⦈)"
  using rml_lens[OF rm] l by (auto simp: simp_lens_def)

corollary ms_simp_remove_clause'_full:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full H F R X Z ss" and us: "s_use_simp ss" and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. rml (clits (sb ss) x) (nv (sb ss)) ss ss1 ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             swf H (insert x R) X Z (remove_eff (sb ss) x) ∧ α (remove_eff (sb ss) x) = α (sb ss) ∧
             simp_lens (ss1⦇sb := remove_eff (sb ss) x⦈))) ∨
     (res = Result 0 ∧ Dead t (bp q)))⦄"
proof -
  note D = simp_wf_fullD[OF w]
  have O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)" using D(6,7,12) by simp
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_remove_clause'_spec_k[OF r k ed D(3) xc xR lk D(8)[OF us] D(9)[OF us] O]])
    using rml_simp_lens[OF _ D(2)] us by (auto split: if_splits)
qed

text ‹The caller re-establishes ‹simp_wf_occ› as in ‹simp_wf_occ_remove›; the
  lengths come with the result of the C spec.›
lemma simp_wf_full_remove:
  assumes w: "simp_wf_full H F R X Z ss" and us: "s_use_simp ss"
    and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1"
    and w': "swf H (insert x R) X Z (remove_eff (sb ss) x)"
    and sub: "∃D∈set (scur (ss1⦇sb := remove_eff (sb ss) x⦈)). set D ⊆ set (clits (sb ss) x)"
  shows "simp_wf_full H F (insert x R) X Z (ss1⦇sb := remove_eff (sb ss) x⦈)"
  by (rule simp_wf_fullI[OF simp_wf_occ_remove[OF simp_wf_fullD(1)[OF w] us xc xR rm w' sub]
        rml_simp_lens[OF rm simp_wf_fullD(2)[OF w]]])

section ‹‹ms_simp_clean_occ›, ‹ms_simp_clean_all_occ››

corollary ms_simp_clean_occ'_full:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H F R X Z ss" and u: "s_use_simp ss" and vb: "v < 2^31"
  shows "ms_simp_clean_occ' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss)
           then res = Result 1 ∧ sr.simp_rep t q (clean_occ_eff ss (nat v)) ∧
                simp_wf_full H F R X Z (clean_occ_eff ss (nat v)) ∧ simp_step q s t
           else res = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_occ'_wf[OF r simp_wf_fullD(1)[OF w] u vb]])
  using simp_wf_fullD(2)[OF w] by (auto simp: simp_wf_full_def clean_occ_eff_def split: if_splits)

corollary ms_simp_clean_all_occ'_full:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H F R X Z ss" and u: "s_use_simp ss"
  shows "ms_simp_clean_all_occ' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (occ_clean_all_eff ss) ∧
                simp_wf_full H F R X Z (occ_clean_all_eff ss) ∧ simp_step q s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_all_occ'_wf[OF r simp_wf_fullD(1)[OF w] u]])
  using simp_wf_fullD(2)[OF w] by (auto simp: simp_wf_full_def occ_clean_all_eff_def split: if_splits)

section ‹‹simp_record_literal›, ‹simp_record_clause› (lengths only)›

corollary simp_record_literal'_lens:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and l: "simp_lens ss"
  shows "simp_record_literal' q lt ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ 0 ≤ lit_of lt ∧ sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of lt)⦈) ∧
       simp_lens (ss⦇s_ecl := s_ecl ss @ rec_unit (lit_of lt)⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF simp_record_literal'_spec[OF r sd]]) (use l in auto)

corollary simp_record_clause'_lens:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and wf: "arena_wf' (ar (sb ss))" and l: "simp_lens ss"
  shows "simp_record_clause' q var x ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 1 ∧ x ∈ arefs (ar (sb ss)) ∧ (∀l∈set (c_lits (cl (sb ss) x)). 0 ≤ l) ∧
        (∃k<length (c_lits (cl (sb ss) x)). c_lits (cl (sb ss) x) ! k div 2 = var) ∧ 0 ≤ var ∧
        length (c_lits (cl (sb ss) x)) ≤ 0xFFFFFFFF ∧
        sr.simp_rep t q (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈) ∧
        simp_lens (ss⦇s_ecl := s_ecl ss @ rec_clause (nat var) (c_lits (cl (sb ss) x))⦈)) ∨
      (res = Result 0 ∧ (∃E. sr.simp_rep t q (sfail (ss⦇s_ecl := E⦈))) ∧ sr.SDead t q))⦄"
  by (rule runs_to_weaken[OF simp_record_clause'_spec[OF r sd wf]]) (use l in auto)

section ‹Garbage collection in simplifier mode›

lemma sgc_res_lens:
  assumes l: "simp_lens ss" and e: "sv (sgc_res ss ρ T) = sv ss"
  shows "simp_lens (sgc_res ss ρ T)"
  using l simp_lens_sv[OF e]
  by (simp add: simp_lens_def sgc_res_def cleanup_eff_def occ_clean_all_eff_def)

corollary ms_solver_garbage_collect'_full:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H F R X Z ss" and on: "s_use_simp ss"
    and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_garbage_collect' (bp q) ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧ ((res = Result 0 ∧ Dead t (bp q)) ∨
     (res = Result 1 ∧ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_full H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss)))⦄"
  apply (rule runs_to_weaken[OF ms_solver_garbage_collect'_wf[OF r simp_wf_fullD(1)[OF w] on simp_wf_fullD(4)[OF w] sd h hn]])
  using sgc_res_lens[OF simp_wf_fullD(2)[OF w]] by (blast intro: simp_wf_fullI)

corollary ms_solver_check_garbage'_full:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_full H F R X Z ss" and on: "s_use_simp ss"
    and sd: "sdisj q s"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
  shows "ms_solver_check_garbage' (bp q) fr ∙ s ⦃λres t. sskeep q s t ∧ simp_step q s t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss s t)) ∨
      (res = Result 1 ∧ (t = s ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss ρ T) ∧
        simp_wf_full H F {} {s_tmpunit (sgc_res ss ρ T)} Z' (sgc_res ss ρ T) ∧ sv (sgc_res ss ρ T) = sv ss))))⦄"
  apply (rule runs_to_weaken[OF ms_solver_check_garbage'_wf[OF r simp_wf_fullD(1)[OF w] on simp_wf_fullD(4)[OF w] sd h hn]])
  using sgc_res_lens[OF simp_wf_fullD(2)[OF w]] by (blast intro: simp_wf_fullI)

section ‹‹ms_solver_simplify› in simplifier mode›

text ‹SMaintain2's ‹ssimp_res› forgets the relation between the result state
  and the entry state (∃ss'), so ‹simp_lens› cannot be re-established from
  ‹ms_solver_simplify'_simp_wf'›.  Its proof is parametric in the collection
  relation (‹ms_solver_simplify'_simp2›, ‹cg_hyp›), so we re-run it with a
  collection relation that also carries ‹simp_lens›, and record that the
  variable count is kept.›

definition GPf :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "GPf H F R X Z ss1 ⟷ GPw H F R X Z ss1 ∧ simp_lens ss1"

definition GQf :: "64 word ⇒ formula ⇒ sst ⇒ sst ⇒ bool" where
  "GQf H F ss1 ss2 ⟷ GQw H F ss1 ss2 ∧ (simp_lens ss1 ⟶ simp_lens ss2)"

lemma GQf_W0: "GQf H F ss1 ss2 ⟹ W0 (sb ss2)"
  unfolding GQf_def using GQw_W0 by blast

lemma cg_hyp_full: "cg_hyp q (GPf H F R X Z) (GQf H F)"
  unfolding cg_hyp_def
proof (intro allI impI)
  fix u ss1 fr assume r: "sr.simp_rep u q ss1" and sd: "sdisj q u" and g: "GPf H F R X Z ss1"
  have G: "simp_wf_occ H F R X Z ss1" "s_use_simp ss1" "¬ failed (sb ss1)"
    "coll_hook (hooks (sb ss1)) = ptr_val core.simp_collect_hook" "coll_hook (hooks (sb ss1)) ≠ 0"
    "simp_lens ss1"
    using g unfolding GPf_def GPw_def by blast+
  show "ms_solver_check_garbage' (bp q) fr ∙ u ⦃λres v. sskeep q u v ∧ simp_step q u v ∧
         ((res = Result 0 ∧ Dead v (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep v q ss2 ∧ GQf H F ss1 ss2)))⦄"
  proof (rule runs_to_weaken[OF ms_solver_check_garbage'_wf[OF r G(1) G(2) G(3) sd G(4) G(5)]])
    fix res t
    assume a: "sskeep q u t ∧ simp_step q u t ∧
     ((res = Result 0 ∧ (Dead t (bp q) ∨ sfailed q ss1 u t)) ∨
      (res = Result 1 ∧ (t = u ∨ (∃ρ T Z'. sr.simp_rep t q (sgc_res ss1 ρ T) ∧
        simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T) ∧ sv (sgc_res ss1 ρ T) = sv ss1))))"
    have dd: "Dead t (bp q)" if "sfailed q ss1 u t"
    proof -
      have "sr.simp_rep t q (sfail ss1)" using that by (simp add: sfailed_def)
      then show ?thesis using DeadI[OF sr.simp_rep_base] by simp
    qed
    have g1: "GQf H F ss1 ss1" using G(1,2) by (auto simp: GQf_def GQw_def)
    have g2: "GQf H F ss1 (sgc_res ss1 ρ T)"
      if "simp_wf_occ H F {} {s_tmpunit (sgc_res ss1 ρ T)} Z' (sgc_res ss1 ρ T)" "sv (sgc_res ss1 ρ T) = sv ss1" for ρ T Z'
      using that G(2) sgc_res_lens[OF _ that(2)] by (auto simp: GQf_def GQw_def sgc_res_def)
    show "sskeep q u t ∧ simp_step q u t ∧
         ((res = Result 0 ∧ Dead t (bp q)) ∨ (res = Result 1 ∧ (∃ss2. sr.simp_rep t q ss2 ∧ GQf H F ss1 ss2)))"
      using a dd g1 g2 r by blast
  qed
qed

text ‹The result of ‹ms_solver_simplify› with the full invariant: as
  ‹ssimp_res›, plus ‹nv› kept in the UNSAT and continue branches and
  ‹simp_wf_full› for the continue branch.›
definition ssimp_res_full :: "64 word ⇒ formula ⇒ sst ⇒ MsSimpSolver_C ptr ⇒ 8 word ptr ⇒
    (unit, 8 word) exception_or_result ⇒ lifted_globals ⇒ bool" where
  "ssimp_res_full H F ss q out r t ≡
     (r = Result 0 ∧ Dead t (bp q)) ∨
     (r = Result 1 ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
        (∃c. sr.simp_rep t q (ss⦇sb := c⦈) ∧ ¬ ok c ∧ nv c = nv (sb ss))) ∨
     (r = Result 1 ∧ heap_w8 t out = 1 ∧
        (∃ss' R' X' Z'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X' Z' ss' ∧ s_use_simp ss' ∧
                        nv (sb ss') = nv (sb ss)))"

theorem ms_solver_simplify'_full:
  assumes r: "sr.simp_rep s q ss" and wF: "simp_wf_full H F R X Z ss" and u: "s_use_simp ss"
    and h: "coll_hook (hooks (sb ss)) = ptr_val core.simp_collect_hook" and hn: "coll_hook (hooks (sb ss)) ≠ 0"
    and nrs: "¬ remove_satisfied (cfg (sb ss))" and le: "lent ss"
    and sd: "sdisj q s" and lo: "ssloc q s (ptr_span out)" and vo: "IS_VALID(8 word) s out"
  shows "ms_solver_simplify' (bp q) out ∙ s ⦃λr t. smstep q s (ptr_span out) t ∧ sskeep q s t ∧
           (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧ ssimp_res_full H F ss q out r t⦄"
proof -
  have w: "simp_wf_occ H F R X Z ss" and ls: "simp_lens ss" using wF by (simp_all add: simp_wf_full_def)
  note xf = spg_xf_holds[of H R X Z]
  have sw: "swf H R X Z (sb ss)" by (rule simp_wf_occD(2)[OF w])
  have si: "simp_inv F ss" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF w]])
  have rsR: "remove_satisfied (cfg (sb ss)) ⟹ R = {}" using nrs by simp
  have pnv: "nv c1 = nv (sb ss)" if "spg_post H R X Z (sb ss) c1 cr" for c1 cr
    using spg_postD(1)[OF that] by (simp add: prel_def)
  have GPI: "GPf H F R X Z (ss⦇sb := simp_removed c1⦈)"
    if okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" and pp: "spg_post H R X Z (sb ss) c1 cref_undef" for c1
  proof -
    have w1: "simp_wf_occ H F R X Z (ss⦇sb := simp_removed c1⦈)" by (rule spg_removed_simp_wf[OF w d0 okS le xf nrs pp])
    have nf: "¬ failed (simp_removed c1)"
      using swfD(1)[OF simp_wf_occD(2)[OF w1]] by (simp add: W0_def)
    have hk: "hooks (simp_removed c1) = hooks (sb ss)" using spg_postD(1)[OF pp] by (simp add: prel_def)
    have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF pp] by (simp add: simp_lens_sb)
    show ?thesis using w1 u nf hk h hn l1 by (simp add: GPf_def GPw_def)
  qed
  show ?thesis
  proof (rule runs_to_weaken[OF ms_solver_simplify'_simp2[OF cg_hyp_full GQf_W0 r sw rsR sd lo vo GPI]])
    fix res t
    assume a: "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_post H R X Z (GQf H F) ss q out res t ∧ sentry ss q out res t"
    have P: "ssimp_post H R X Z (GQf H F) ss q out res t" and E: "sentry ss q out res t" using a by simp_all
    have nok: "¬ satisfiable F" if "¬ ok (sb ss)" using si that by (simp add: simp_inv_def)
    have "ssimp_res_full H F ss q out res t"
      using P unfolding ssimp_post_def
    proof (elim disjE conjE exE)
      assume "res = Result 0" "Dead t (bp q)"
      then show ?thesis by (simp add: ssimp_res_full_def)
    next
      assume a2: "res = Result 1" "¬ ok (sb ss)" "sr.simp_rep t q ss" "heap_w8 t out = 0"
      have "sr.simp_rep t q (ss⦇sb := sb ss⦈)" using a2(3) by simp
      then show ?thesis using a2 nok unfolding ssimp_res_full_def by blast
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
      then show ?thesis using a3 pnv[OF a3(3)] unfolding ssimp_res_full_def by fastforce
    next
      fix c1
      assume a4: "res = Result 1" "heap_w8 t out = 1" "spg_post H R X Z (sb ss) c1 cref_undef"
        "sr.simp_rep t q (ss⦇sb := c1⦈)"
      have okS: "ok (sb ss)" and d0: "tlim (sb ss) = []" using E a4(1,2) by (auto simp: sentry_def)
      have "simp_wf_occ H F R X Z (ss⦇sb := c1⦈)" by (rule spg_simp_wf[OF w d0 okS le xf a4(3)])
      moreover have "simp_lens (ss⦇sb := c1⦈)" using ls pnv[OF a4(3)] by (simp add: simp_lens_sb)
      ultimately show ?thesis using a4 u pnv[OF a4(3)] unfolding ssimp_res_full_def
        by (fastforce intro: simp_wf_fullI)
    next
      fix c1
      assume a5: "spg_post H R X Z (sb ss) c1 cref_undef" "stail_post (GQf H F) (ss⦇sb := simp_removed c1⦈) q out res t"
      have l1: "simp_lens (ss⦇sb := simp_removed c1⦈)" using ls pnv[OF a5(1)] by (simp add: simp_lens_sb)
      show ?thesis using a5(2) unfolding stail_post_def
      proof (elim disjE conjE exE)
        assume "res = Result 0" "Dead t (bp q)"
        then show ?thesis by (simp add: ssimp_res_full_def)
      next
        fix ss2 HH IX
        assume b: "res = Result 1" "heap_w8 t out = 1" "GQf H F (ss⦇sb := simp_removed c1⦈) ss2" "rebuild_ok (sb ss2) HH IX"
          "sr.simp_rep t q (ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈)"
        obtain R' X' Z' where w2: "simp_wf_occ H F R' X' Z' ss2" and u2: "s_use_simp ss2"
          and sv2: "sv ss2 = sv (ss⦇sb := simp_removed c1⦈)" and l2: "simp_lens ss2"
          using b(3) l1 by (auto simp: GQf_def GQw_def)
        let ?S = "ss2⦇sb := simpdb_upd (rebuild_eff (sb ss2) HH IX) (length (trail (sb ss2)))⦈"
        have n2: "nv (sb ss2) = nv (sb ss)" using simp_lens_sv[OF sv2] pnv[OF a5(1)] by simp
        have nS: "nv (sb ?S) = nv (sb ss2)" by (simp add: simpdb_upd_def)
        have "simp_wf_occ H F R' X' Z' ?S" by (rule simp_wf_occ_tail[OF w2 b(4)])
        moreover have "simp_lens ?S" using l2 nS by (simp add: simp_lens_sb)
        ultimately show ?thesis using b u2 n2 nS unfolding ssimp_res_full_def
          by (fastforce intro: simp_wf_fullI)
      qed
    qed
    then show "smstep q s (ptr_span out) t ∧ sskeep q s t ∧ (∀x∈ptr_span out. heap_typing t x = heap_typing s x) ∧
      ssimp_res_full H F ss q out res t" using a by simp
  qed
qed

end
