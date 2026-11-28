(* SIMP_PLAN WP6: the simp_wf_full2 form (core/Simp_Inv2.thy: simp_wf_full and
   qnt, s_tmpunit ∉ set s_queue) of SAddClause_Full.ms_simp_add_clause'_full.
   The add keeps s_tmpunit and either keeps the queue or appends the fresh
   clause reference (sacfr, SAddClause4), which is not s_tmpunit: the dummy
   unit is an arena reference while simplification is on (X = {s_tmpunit}). *)
theory SAddClause_Full2
  imports Simp_Inv2
begin

lemma tmpunit_aref:
  assumes w: "simp_wf_full H F R X Z ss" and u: "s_use_simp ss"
  shows "s_tmpunit ss ∈ arefs (ar (sb ss))"
proof -
  note W = simp_wf_occD(1)[OF simp_wf_fullD(1)[OF w]]
  have Xe: "X = {s_tmpunit ss}" by (rule simp_wfD(4)[OF W u])
  have "X ⊆ arefs (ar (sb ss))" using SW5_X_alive[OF swfD(6)[OF simp_wfD(1)[OF W]]] by (auto simp: alive_def)
  then show ?thesis using Xe by simp
qed

lemma sacfr_qnt:
  assumes f: "sacfr ss ss'" and q: "qnt ss" and a: "s_use_simp ss ⟹ s_tmpunit ss ∈ arefs (ar (sb ss))"
  shows "qnt ss'"
  using f q a by (auto simp: sacfr_def qnt_def)

corollary ms_simp_add_clause'_full2:
  assumes r: "sr.simp_rep s q ss" and sd: "sdisj q s" and ed: "elim_fn_distinct"
    and w: "simp_wf_full2 H F R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and lent: "∀r∈set (lrn (sb ss)). scur ss ⊨c clits (sb ss) r"
    and lel: "∀r∈set (lrn (sb ss)). ∀l∈set (clits (sb ss) r). lit_var l ∉ velim (sv ss)"
    and ir: "irep s lp C" and ls: "lsep s (bp q) lp" and dl: "int.fp s lp ∩ sr.sofp s q = {}"
    and ro: "root_ptr_valid (heap_typing s) out" and od: "ptr_span out ∩ (sr.ssfp s q ∪ int.fp s lp) = {}"
  shows "ms_simp_add_clause' q lp out ∙ s ⦃λres t. sastep q lp (ptr_span out) s t ∧
     (∀y∈ptr_span out. heap_typing t y = heap_typing s y) ∧ (∃W. irep t lp W) ∧
     ((res = Result 1 ∧ (∃ss'. sr.simp_rep t q ss' ∧ simp_wf_full2 H (F @ [C]) R X Z ss' ∧ tlim (sb ss') = [] ∧
         s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss ∧
         (heap_w8 t out ≠ 0 ⟷ ok (sb ss')))) ∨
      (res = Result 0 ∧ sr.SDead t q))⦄"
proof -
  have w1: "simp_wf_full H F R X Z ss" and qn: "qnt ss" using w by (simp_all add: simp_wf_full2_def)
  have tu: "s_use_simp ss ⟹ s_tmpunit ss ∈ arefs (ar (sb ss))" by (rule tmpunit_aref[OF w1])
  show ?thesis
    by (rule runs_to_weaken[OF ms_simp_add_clause'_full[OF r sd ed w1 d0 nrc lent lel ir ls dl ro od]])
       (use sacfr_qnt[OF _ qn tu] in ‹auto simp: simp_wf_full2_def›)
qed

end
