(* WP5 Simp_Elim3: ms_simp_eliminate_var', continued from Simp_Elim2.

   The resolvent step ev_abody (merge of one positive/negative pair into
   add_tmp, then ev_add when the merge is not a tautology) and the relations
   the resolvent loop carries. *)
theory Simp_Elim3
  imports Simp_Elim2
begin

section ‹Fields the merge counter and ‹add_tmp› do not affect›

lemma simp_wf_full_merges[simp]:
  "simp_wf_full H F R X Z (ss⦇s_merges := m⦈) = simp_wf_full H F R X Z ss"
  by (simp add: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def occ_ext_def slen_ok_def simp_lens_def
                occ_inv_def queue_ok_def sv_def slive_def[abs_def] scur_def selim_def sfroz_def sdec_def)


lemma simp_wf_full_merges_addtmp[simp]:
  "simp_wf_full H F R X Z (ss⦇s_merges := m, sb := addtmp_update f (sb ss)⦈) = simp_wf_full H F R X Z ss"
proof -
  have "ss⦇s_merges := m, sb := addtmp_update f (sb ss)⦈ = (ss⦇sb := addtmp_update f (sb ss)⦈)⦇s_merges := m⦈" by simp
  then show ?thesis by (simp only: simp_wf_full_merges simp_wf_full_addtmp)
qed

text ‹What one resolvent step keeps relative to the state before it.›
definition rstep :: "lit list ⇒ sst ⇒ sst ⇒ bool" where
  "rstep C ss ss' ⟷ tlim (sb ss') = [] ∧ s_use_rcheck ss' = s_use_rcheck ss ∧ sacfr ss ss' ∧ sakeep ss ss' ∧
     s_bwd_assigns ss' = s_bwd_assigns ss ∧ sacoc C ss ss' ∧ s_use_simp ss' = s_use_simp ss"

lemma sabf_upd[simp]:
  "sabf (ss⦇s_merges := m⦈) ss' = sabf ss ss'"
  "sabf (ss⦇sb := addtmp_update f (sb ss)⦈) ss' = sabf ss ss'"
  "sabf (ss⦇s_merges := m, sb := addtmp_update f (sb ss)⦈) ss' = sabf ss ss'"
  "sabf ss (ss'⦇s_merges := m⦈) = sabf ss ss'"
  "sabf ss (ss'⦇sb := addtmp_update f (sb ss')⦈) = sabf ss ss'"
  "sabf ss (ss'⦇s_merges := m, sb := addtmp_update f (sb ss')⦈) = sabf ss ss'"
  by (simp_all add: sabf_def slive_def clits_def cl_def)

lemma rstep_upd[simp]:
  "rstep C (ss⦇s_merges := m⦈) ss' = rstep C ss ss'"
  "rstep C (ss⦇sb := iupd IAddTmp f (sb ss)⦈) ss' = rstep C ss ss'"
  "rstep C ss (ss'⦇s_merges := m⦈) = rstep C ss ss'"
  "rstep C ss (ss'⦇sb := iupd IAddTmp f (sb ss')⦈) = rstep C ss ss'"
  by (simp_all add: rstep_def sacfr_def sakeep_def sacoc_def)

lemma rstep_refl: "tlim (sb ss) = [] ⟹ rstep [] ss ss"
  by (simp add: rstep_def sacfr_def sakeep_def sacoc_def)

text ‹The resolvents of one pair: none for a tautology, else the merge.›
definition rres :: "nat ⇒ lit list ⇒ lit list ⇒ lit list list ⇒ bool" where
  "rres v A B Cs ⟷ (merge v A B = None ∧ Cs = []) ∨ (∃rs. merge v A B = Some rs ∧ Cs = [rs])"

text ‹Copy of ‹Simp_Subsume.nstep_trans› (not an ancestor).›
lemma ev_nstep_trans:
  assumes 1: "nstep q X s t" and 2: "nstep q X t u"
    and xl: "∀x∈X. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t)"
  shows "nstep q X s u"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ X) s t" "sr.ssfp t q ⊆ sr.ssfp s q ∪ B1"
    using 1 by (auto simp: nstep_def)
  obtain B2 where b2: "sfresh t (sr.ssfp t q) B2" "lframe (sr.ssfp t q ∪ B2 ∪ X) t u" "sr.ssfp u q ⊆ sr.ssfp t q ∪ B2"
    using 2 by (auto simp: nstep_def)
  have x2: "X ∩ B2 = {}" using b2(1) xl by (auto simp: sfresh_def)
  have fr: "lframe (sr.ssfp s q ∪ (B1 ∪ B2) ∪ X) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (sr.ssfp s q) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ sr.ssfp s q ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" using x by blast
      then have xX: "x ∉ X" using x2 by blast
      have ty: "heap_typing t x = heap_typing s x" using False xX lframe_typing_out[OF b1(2)] by blast
      have "x ∉ sr.ssfp t q" using False b1(3) by blast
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
  show ?thesis unfolding nstep_def using fr sf b2(3) b1(3) by blast
qed

lemma xstep_nstep: "xstep q X s t ⟹ nstep q X s t"
  by (simp add: xstep_def nstep_def)

text ‹An ‹nstep› keeps the value of an 8-bit cell outside its write set that
  is typed, outside the footprint and not stack-free.›
lemma nstep_w8:
  assumes st: "nstep q X s t" and c: "∀a∈ptr_span p. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    and x: "ptr_span p ∩ X = {}"
  shows "heap_w8 t p = heap_w8 s p"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t"
    using st by (auto simp: nstep_def)
  have "ptr_span p ∩ B = {}" using b(1) c by (auto simp: sfresh_def)
  then have "ptr_span p ∩ (sr.ssfp s q ∪ B ∪ X) = {}" using c x by blast
  then show ?thesis by (rule ev_lframe_w8[OF b(2)])
qed


section ‹One resolvent step (‹ev_abody›)›

text ‹The body inside the stack cell ‹merged›.›
definition ev_mrg where
  "ev_mrg solver bs positive negative var consistent i j merged⇩p ≡ do {
          liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s positive);
                      guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
                      guard (λs. IS_VALID(MsCRefVec_C) s negative);
                      guard (λs. IS_VALID(32 word) s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j)) });
          left ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s positive) +⇩p uint i));
          right ← gets (λs. heap_w32 s (MsCRefVec_C.data_C (heap_MsCRefVec_C s negative) +⇩p uint j));
          ret'_Bool'1 ← liftE (ms_simp_merge' solver left right var (PTR(MsIntVec_C) &(bs→[''add_tmp_C''])) merged⇩p);
          when (ret'_Bool'1 = 0) (throw (Inl (Inr ())));
          guard (λs. IS_VALID(8 word) s merged⇩p);
          condition (λs. heap_w8 s merged⇩p ≠ 0) (ev_add solver bs consistent) skip
        }"

lemma ev_abody_eq:
  "ev_abody solver bs positive negative var consistent i = (λj. do {
     heap_w8.guard_with_fresh_stack_ptr 1 (λt. UNIV) (ev_mrg solver bs positive negative var consistent i j);
     liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s negative); return (j + 1) })
   })"
  unfolding ev_abody_def ev_mrg_def by (rule refl)

lemma ev_mrg_spec:
  fixes inz :: lifted_globals and mp cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep S q ss" and k: "okeep q inz S"
    and w: "simp_wf_full H Gs R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and l0: "lrn (sb ss) = []" and okc: "ok (sb ss)" and hc: "heap_w8 S cv ≠ 0"
    and aw: "arena_wf' (ar (sb ss))"
    and cp: "cref.rep S pp P" and cn: "cref.rep S nn N"
    and dpp: "cref.fp S pp ∩ (sr.ssfp S q ∪ ptr_span mp ∪ ptr_span cv) = {}"
    and dnn: "cref.fp S nn ∩ (sr.ssfp S q ∪ ptr_span mp ∪ ptr_span cv) = {}"
    and i: "unat i < length P" and j: "unat j < length N"
    and Pa: "P ! unat i ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (P ! unat i)). 0 ≤ l"
    and Na: "N ! unat j ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (N ! unat j)). 0 ≤ l"
    and v: "0 ≤ var" "var < 2^31"
    and rm: "root_ptr_valid (heap_typing S) mp" and dm: "ptr_span mp ∩ sr.ssfp S q = {}"
    and rc: "root_ptr_valid (heap_typing S) cv" and dc: "ptr_span cv ∩ sr.ssfp S q = {}"
    and mc: "ptr_span mp ∩ ptr_span cv = {}"
  shows "ev_mrg q (bp q) pp nn var cv i j mp ∙ S ⦃λres t. okeep q inz t ∧ nstep q (ptr_span mp ∪ ptr_span cv) S t ∧
     (∀y∈ptr_span mp ∪ ptr_span cv. heap_typing t y = heap_typing S y) ∧
     cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧
     cref.fp t pp = cref.fp S pp ∧ cref.fp t nn = cref.fp S nn ∧
     (∃ss'. sr.simp_rep t q ss' ∧ (res = Exn (Inl (Inr ())) ∨
        ((res = Result () ∨ res = Exn (Inr ())) ∧
         (∃Cs. rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) Cs ∧
               simp_wf_full H (Gs @ Cs) R X Z ss' ∧ rstep (concat Cs) ss ss') ∧
         (heap_w8 t cv ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result () ⟷ ok (sb ss')))))⦄"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have ua: "uint i = int (unat i)" "uint j = int (unat j)" by (rule uint_nat)+
  have gv: "IS_VALID(32 word) S (MsCRefVec_C.data_C (heap_MsCRefVec_C S pp) +⇩p uint i)"
    "IS_VALID(32 word) S (MsCRefVec_C.data_C (heap_MsCRefVec_C S nn) +⇩p uint j)"
    using cref.rep_cell_valid[OF cp, of "unat i"] cref.rep_cap[OF cp] i
          cref.rep_cell_valid[OF cn, of "unat j"] cref.rep_cap[OF cn] j unfolding ua by simp_all
  have hv: "heap_w32 S (MsCRefVec_C.data_C (heap_MsCRefVec_C S pp) +⇩p uint i) = P ! unat i"
    "heap_w32 S (MsCRefVec_C.data_C (heap_MsCRefVec_C S nn) +⇩p uint j) = N ! unat j"
    using cref.rep_cell_val[OF cp i] cref.rep_cell_val[OF cn j] unfolding ua by simp_all
  have pv: "IS_VALID(MsCRefVec_C) S pp" "IS_VALID(MsCRefVec_C) S nn" by (rule cref.rep_valid[OF cp], rule cref.rep_valid[OF cn])
  have GL: "ms_arena_get_const' (sar (bp q)) (P ! unat i) S = Some (cpt S (sar (bp q)) (ar (sb ss)) (P ! unat i))"
    using get_const_w2[OF r aw] Pa(1) by simp
  have GR: "ms_arena_get_const' (sar (bp q)) (N ! unat j) S = Some (cpt S (sar (bp q)) (ar (sb ss)) (N ! unat j))"
    using get_const_w2[OF r aw] Na(1) by simp
  have MP: "mclause S q (cpt S (sar (bp q)) (ar (sb ss)) (P ! unat i)) (aclause (ar (sb ss)) (P ! unat i))"
    by (rule arena_mclause_w2[OF r aw Pa(1)]) (use Pa(2) in ‹simp add: clits_def cl_def›)
  have MQ: "mclause S q (cpt S (sar (bp q)) (ar (sb ss)) (N ! unat j)) (aclause (ar (sb ss)) (N ! unat j))"
    by (rule arena_mclause_w2[OF r aw Na(1)]) (use Na(2) in ‹simp add: clits_def cl_def›)
  have OO: "IS_VALID(8 word) S mp" by (rule core.root_ptr_valid_ptr_valid[OF rm])
  have ons: "ptr_span mp ∩ stack_free (heap_typing S) = {}" using root_valid_not_stack_free[OF rm nsb] by blast
  note M0 = ms_simp_merge'_spec_ty[OF r v(2) GL GR MP MQ OO dm ons]
  have so: "ptr_span (socc q) ⊆ sr.ssfp S q" by (rule socc_ssfp[OF r])
  have MK: "ms_simp_merge' q (P ! unat i) (N ! unat j) var (ivp (bp q) IAddTmp) mp ∙ S ?⦃λ_ t. okeep q inz t⦄"
  proof -
    note KH = OH[unfolded ocp_hyp_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF k]
    show ?thesis by (rule KH) (use dm so in blast)
  qed
  note M = runs_to_partial_runs_to_fuse[OF MK M0]
  have eq: "ivp (bp q) IAddTmp = PTR(MsIntVec_C) &(q→[''base_C'', ''add_tmp_C''])" by (simp add: field_lvalue_def)
  have cvo: "∀a∈ptr_span cv. a ∉ sr.ssfp S q ∧ fst (heap_typing S a) ∧ a ∉ stack_free (heap_typing S)"
    using dc root_ptr_valid_typed[OF rc] root_valid_not_stack_free[OF rc nsb] by blast
  have mpo: "∀a∈ptr_span mp. a ∉ sr.ssfp S q ∧ fst (heap_typing S a) ∧ a ∉ stack_free (heap_typing S)"
    using dm root_ptr_valid_typed[OF rm] root_valid_not_stack_free[OF rm nsb] by blast
  ― ‹Facts after the merge (an ‹xstep› naming ‹mp› that keeps its typing).›
  have AFT: "nstep q (ptr_span mp ∪ ptr_span cv) S t ∧ (∀y∈ptr_span mp ∪ ptr_span cv. heap_typing t y = heap_typing S y) ∧
      cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧
      cref.fp t pp = cref.fp S pp ∧ cref.fp t nn = cref.fp S nn ∧ heap_w8 t cv = heap_w8 S cv ∧ root_ptr_valid (heap_typing t) cv ∧ ptr_span cv ∩ sr.ssfp t q = {} ∧
      (∀a∈ptr_span mp. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)) ∧
      (∀a∈ptr_span cv. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t))"
    if x: "xstep q (ptr_span mp) S t" and ty: "∀y∈ptr_span mp. heap_typing t y = heap_typing S y" for t
  proof -
    note n = xstep_nstep[OF x]
    note AV = nstep_avoid[OF n cvo] and AM = nstep_avoid[OF n mpo]
    have tyc: "∀y∈ptr_span cv. heap_typing t y = heap_typing S y" using AV mc by blast
    have K1: "cref.rep t pp P ∧ cref.fp t pp = cref.fp S pp ∧ cref.fp t pp ∩ sr.ssfp t q = {}"
      by (rule cref_fr.keep_nstep[OF cp n]) (use dpp in blast)
    have K2: "cref.rep t nn N ∧ cref.fp t nn = cref.fp S nn ∧ cref.fp t nn ∩ sr.ssfp t q = {}"
      by (rule cref_fr.keep_nstep[OF cn n]) (use dnn in blast)
    have hw: "heap_w8 t cv = heap_w8 S cv" by (rule nstep_w8[OF n cvo]) (use mc in blast)
    have rct: "root_ptr_valid (heap_typing t) cv" by (rule root_ptr_valid_cong[OF rc]) (use tyc in simp)
    have sft: "∀a∈ptr_span cv ∪ ptr_span mp. a ∉ stack_free (heap_typing t)"
    proof
      fix a assume a: "a ∈ ptr_span cv ∪ ptr_span mp"
      have sp: "ptr_span (PTR(stack_byte) a) = {a}" by (auto simp: size_of_def intvl_def)
      have "heap_typing t a = heap_typing S a" using a tyc ty by blast
      then show "a ∉ stack_free (heap_typing t)"
        using a cvo mpo root_ptr_valid_frame[of "PTR(stack_byte) a" "heap_typing S" "heap_typing t"] sp
        by (auto simp: stack_free_def)
    qed
    show ?thesis
      using nstep_mono[OF n, of "ptr_span mp ∪ ptr_span cv"] tyc ty K1 K2 hw rct AV AM sft cvo mpo by auto
  qed
  show ?thesis
    unfolding ev_mrg_def
    apply runs_to_vcg
    using pv gv apply simp_all
    apply (simp only: hv)
    apply (rule runs_to_weaken[OF M[unfolded eq]])
    subgoal premises PP for res t
    proof -
      have kt: "okeep q inz t" using PP by simp
      from PP(5)[THEN conjunct2] show ?thesis
      proof (elim disjE conjE exE)
        fix m acc assume rs: "res = Result 0"
          and rt: "sr.simp_rep t q (sfail (ss⦇s_merges := m, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈))"
          and x: "xstep q (ptr_span mp) S t" and ty: "∀y∈ptr_span mp. heap_typing t y = heap_typing S y"
        note A = AFT[OF x ty]
        show ?thesis unfolding rs apply simp apply runs_to_vcg using A kt rt by auto
      next
        assume rs: "res = Result 1" and x: "xstep q (ptr_span mp) S t"
          and ty: "∀y∈ptr_span mp. heap_typing t y = heap_typing S y"
          and MC: "case merge (nat var) (c_lits (aclause (ar (sb ss)) (P ! unat i))) (c_lits (aclause (ar (sb ss)) (N ! unat j))) of
                     None ⇒ heap_w8 t mp = 0 ∧ (∃acc. sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1,
                              sb := iupd IAddTmp (λ_. acc) (sb (ss⦇s_merges := s_merges ss + 1⦈))⦈))
                   | Some rs ⇒ heap_w8 t mp = 1 ∧ sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1,
                              sb := iupd IAddTmp (λ_. rs) (sb (ss⦇s_merges := s_merges ss + 1⦈))⦈)"
        note A = AFT[OF x ty]
        have vm: "IS_VALID(8 word) t mp" using A core.root_ptr_valid_ptr_valid root_ptr_valid_cong[OF rm] by (metis Un_iff)
        have cl: "c_lits (aclause (ar (sb ss)) x) = clits (sb ss) x" for x by (simp add: clits_def cl_def)
        show ?thesis
        proof (cases "merge (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j))")
          case None
          then obtain acc where h0: "heap_w8 t mp = 0"
              and rt: "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)"
            using MC by (auto simp: cl)
          have RR: "rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) []"
            using None by (simp add: rres_def)
          have RS: "rstep [] ss (ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)"
            using rstep_refl[OF d0] by (simp add: rstep_def sacfr_def sakeep_def sacoc_def)
          have WS: "simp_wf_full H (Gs @ []) R X Z (ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈)"
            using w by simp
          show ?thesis
            unfolding rs apply simp apply runs_to_vcg
            using vm apply simp
            using A kt rt RR RS WS h0 hc okc
            by (auto intro!: exI[of _ "ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. acc) (sb ss)⦈"]
                             exI[of _ "[]"])
        next
          case (Some rsl)
          then have h1: "heap_w8 t mp = 1"
              and rt: "sr.simp_rep t q (ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. rsl) (sb ss)⦈)"
            using MC by (auto simp: cl)
          let ?sm = "ss⦇s_merges := s_merges ss + 1, sb := iupd IAddTmp (λ_. rsl) (sb ss)⦈"
          have wm: "simp_wf_full H Gs R X Z ?sm" using w by simp
          have AD: "ev_add q (bp q) cv ∙ t ⦃λres u. okeep q inz u ∧ nstep q (ptr_span cv) t u ∧
              (∀y∈ptr_span cv. heap_typing u y = heap_typing t y) ∧ (∃ss'. sr.simp_rep u q ss' ∧
              (res = Exn (Inl (Inr ())) ∨ ((res = Result () ∨ res = Exn (Inr ())) ∧
                simp_wf_full H (Gs @ [rsl]) R X Z ss' ∧ rstep rsl ss ss' ∧
                (heap_w8 u cv ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result () ⟷ ok (sb ss')))))⦄"
          proof -
            have rct: "root_ptr_valid (heap_typing t) cv" and dct: "ptr_span cv ∩ sr.ssfp t q = {}" using A by blast+
            show ?thesis
              by (rule runs_to_weaken[OF ev_add_spec[OF OH ed rt kt wm _ _ _ rct dct]])
                 (use d0 nrc l0 in ‹auto simp: rstep_def sacfr_def sakeep_def sacoc_def›)
          qed
          have RR: "rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) [rsl]"
            using Some by (simp add: rres_def)
          show ?thesis
            unfolding rs apply simp apply runs_to_vcg
            using vm apply simp
            using h1 apply simp
            apply (rule runs_to_weaken[OF AD])
            subgoal premises Q for res' u
            proof -
              have n2: "nstep q (ptr_span cv) t u" and ku: "okeep q inz u"
                and tyu: "∀y∈ptr_span cv. heap_typing u y = heap_typing t y" using Q by simp_all
              have mpt: "∀a∈ptr_span mp. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
                using A by blast
              have cvt: "∀a∈ptr_span cv. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
                using A by blast
              note AV2 = nstep_avoid[OF n2 mpt]
              have tym: "∀y∈ptr_span mp. heap_typing u y = heap_typing t y" using AV2 mc by blast
              have n12: "nstep q (ptr_span mp ∪ ptr_span cv) S u"
                by (rule ev_nstep_trans[OF conjunct1[OF A] nstep_mono[OF n2]]) (use mpt cvt in blast)+
              have K1: "cref.rep u pp P ∧ cref.fp u pp = cref.fp t pp ∧ cref.fp u pp ∩ sr.ssfp u q = {}"
                by (rule cref_fr.keep_nstep[OF _ n2]) (use A dpp cref_fr.keep_nstep[OF cp xstep_nstep[OF x]] in auto)
              have K2: "cref.rep u nn N ∧ cref.fp u nn = cref.fp t nn ∧ cref.fp u nn ∩ sr.ssfp u q = {}"
                by (rule cref_fr.keep_nstep[OF _ n2]) (use A dnn cref_fr.keep_nstep[OF cn xstep_nstep[OF x]] in auto)
              show ?thesis using Q n12 K1 K2 tym tyu A ku RR by (auto 0 3)
            qed
            using h1 by simp_all
        qed
      qed
    qed
    done
qed

text ‹One resolvent step: the cell ‹merged› around ‹ev_mrg›.›
theorem ev_abody_spec:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and r: "sr.simp_rep u q ss" and k: "okeep q inz u"
    and w: "simp_wf_full H Gs R X Z ss" and d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss"
    and l0: "lrn (sb ss) = []" and okc: "ok (sb ss)" and hc: "heap_w8 u cv ≠ 0"
    and aw: "arena_wf' (ar (sb ss))"
    and cp: "cref.rep u pp P" and cn: "cref.rep u nn N"
    and dpp: "cref.fp u pp ∩ (sr.ssfp u q ∪ ptr_span cv) = {}"
    and dnn: "cref.fp u nn ∩ (sr.ssfp u q ∪ ptr_span cv) = {}"
    and i: "unat i < length P" and j: "unat j < length N"
    and Pa: "P ! unat i ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (P ! unat i)). 0 ≤ l"
    and Na: "N ! unat j ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (N ! unat j)). 0 ≤ l"
    and v: "0 ≤ var" "var < 2^31"
    and rc: "root_ptr_valid (heap_typing u) cv" and dc: "ptr_span cv ∩ sr.ssfp u q = {}"
  shows "ev_abody q (bp q) pp nn var cv i j ∙ u ⦃λres t. okeep q inz t ∧ nstep q (ptr_span cv) u t ∧
     (∀y∈ptr_span cv. heap_typing t y = heap_typing u y) ∧
     cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp = cref.fp u pp ∧ cref.fp t nn = cref.fp u nn ∧
     cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧
     (∃ss'. sr.simp_rep t q ss' ∧ (res = Exn (Inl (Inr ())) ∨
        ((res = Result (j + 1) ∨ res = Exn (Inr ())) ∧
         (∃Cs. rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) Cs ∧
               simp_wf_full H (Gs @ Cs) R X Z ss' ∧ rstep (concat Cs) ss ss') ∧
         (heap_w8 t cv ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result (j + 1) ⟷ ok (sb ss')))))⦄"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have CELL: "heap_w8.guard_with_fresh_stack_ptr 1 (λt. UNIV) (ev_mrg q (bp q) pp nn var cv i j) ∙ u ⦃λres t.
     okeep q inz t ∧ nstep q (ptr_span cv) u t ∧
     (∀y∈ptr_span cv. heap_typing t y = heap_typing u y) ∧
     cref.rep t pp P ∧ cref.rep t nn N ∧ cref.fp t pp = cref.fp u pp ∧ cref.fp t nn = cref.fp u nn ∧
     cref.fp t pp ∩ sr.ssfp t q = {} ∧ cref.fp t nn ∩ sr.ssfp t q = {} ∧
     (∃ss'. sr.simp_rep t q ss' ∧ (res = Exn (Inl (Inr ())) ∨
        ((res = Result () ∨ res = Exn (Inr ())) ∧
         (∃Cs. rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) Cs ∧
               simp_wf_full H (Gs @ Cs) R X Z ss' ∧ rstep (concat Cs) ss ss') ∧
         (heap_w8 t cv ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result () ⟷ ok (sb ss')))))⦄"
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises PA for d mp vs
    proof -
      let ?S = "heap_w8.stack_ptr_acquire 1 vs mp d u"
      have al: "(mp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using PA by simp
      note sf = stack_alloc_facts[OF al]
      have fr1: "lframe (ptr_span mp) u ?S" and ty1: "heap_typing ?S = d" using w8_stack_acquire[OF al, of vs] by simp_all
      have dms: "ptr_span mp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sf(2) by blast
      have R1: "sr.simp_rep ?S q ss ∧ sr.ssfp ?S q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dms])
      have rv1: "root_ptr_valid (heap_typing ?S) mp" using sf(3) ty1 by simp
      have cvo: "∀a∈ptr_span cv. fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
        using root_ptr_valid_typed[OF rc] root_valid_not_stack_free[OF rc nsb] by blast
      have mc: "ptr_span mp ∩ ptr_span cv = {}" using cvo sf(2) by blast
      have tyc1: "∀y∈ptr_span cv. heap_typing ?S y = heap_typing u y" using lframe_typing_out[OF fr1] mc by blast
      have rc1: "root_ptr_valid (heap_typing ?S) cv" by (rule root_ptr_valid_cong[OF rc]) (use tyc1 in simp)
      have hc1: "heap_w8 ?S cv ≠ 0" using hc ev_lframe_w8[OF fr1, of cv] mc by (simp add: Int_commute)
      have spp: "cref.fp u pp ∩ ptr_span mp = {}" using cref_fr.stack[OF cp] sf(2) by blast
      have snn: "cref.fp u nn ∩ ptr_span mp = {}" using cref_fr.stack[OF cn] sf(2) by blast
      have cp1: "cref.rep ?S pp P ∧ cref.fp ?S pp = cref.fp u pp" by (rule cref_fr.frame[OF cp fr1]) (use spp in blast)
      have cn1: "cref.rep ?S nn N ∧ cref.fp ?S nn = cref.fp u nn" by (rule cref_fr.frame[OF cn fr1]) (use snn in blast)
      have k1: "okeep q inz ?S"
        by (rule okeep_frame[OF k sdisj_acq_w8[OF okeep_sdisj[OF k] al] fr1]) (use dms socc_ssfp[OF r] in blast)
      note MS = ev_mrg_spec[OF OH ed conjunct1[OF R1] k1 w d0 nrc l0 okc hc1 aw conjunct1[OF cp1] conjunct1[OF cn1] _ _
                  i j Pa Na v rv1 _ rc1 _ mc]
      have dpp1: "cref.fp ?S pp ∩ (sr.ssfp ?S q ∪ ptr_span mp ∪ ptr_span cv) = {}" using cp1 R1 dpp spp by blast
      have dnn1: "cref.fp ?S nn ∩ (sr.ssfp ?S q ∪ ptr_span mp ∪ ptr_span cv) = {}" using cn1 R1 dnn snn by blast
      have dm1: "ptr_span mp ∩ sr.ssfp ?S q = {}" using dms R1 by simp
      have dc1: "ptr_span cv ∩ sr.ssfp ?S q = {}" using dc R1 by simp
      show ?thesis
      proof (rule runs_to_weaken[OF MS[OF dpp1 dnn1 dm1 dc1]], goal_cases)
        case (1 res t)
        let ?T = "heap_w8.stack_ptr_release 1 mp t"
        have st: "nstep q (ptr_span mp ∪ ptr_span cv) ?S t" and kt: "okeep q inz t"
          and ty: "∀y∈ptr_span mp ∪ ptr_span cv. heap_typing t y = heap_typing ?S y" using 1 by simp_all
        obtain sst where rt: "sr.simp_rep t q sst" using 1 by blast
        have tym: "∀x∈ptr_span mp. heap_typing t x = d x" using ty ty1 by simp
        have rvt: "root_ptr_valid (heap_typing t) mp" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
        have lr: "lframe (ptr_span mp) t ?T" by (rule w8_stack_release_local[OF al tym])
        note WR = ev_cell_wrapN[OF r sf(2) fr1 rv1 nsb st rt lr]
        have kT: "sdisj q ?T" by (rule sdisj_rel_w8[OF al okeep_sdisj[OF kt] okeep_sdisj[OF k]])
        have dmt: "ptr_span mp ∩ sr.ssfp t q = {}"
        proof -
          have "∀a∈ptr_span mp. a ∉ sr.ssfp ?S q ∧ fst (heap_typing ?S a) ∧ a ∉ stack_free (heap_typing ?S)"
            using dm1 root_ptr_valid_typed[OF rv1] root_valid_not_stack_free[OF rv1 nsb] by blast
          then show ?thesis using nstep_avoid[OF st] by blast
        qed
        have kT': "okeep q inz ?T" by (rule okeep_frame[OF kt kT lr]) (use dmt socc_ssfp[OF rt] in blast)
        have fpp: "cref.fp t pp ∩ ptr_span mp = {}" and fnn: "cref.fp t nn ∩ ptr_span mp = {}"
          using 1 cp1 cn1 spp snn by auto
        have cpT: "cref.rep ?T pp P ∧ cref.fp ?T pp = cref.fp t pp" by (rule cref_fr.frame[OF _ lr]) (use 1 fpp in auto)
        have cnT: "cref.rep ?T nn N ∧ cref.fp ?T nn = cref.fp t nn" by (rule cref_fr.frame[OF _ lr]) (use 1 fnn in auto)
        have tyT: "∀y∈ptr_span cv. heap_typing ?T y = heap_typing u y"
        proof
          fix y assume y: "y ∈ ptr_span cv"
          then have ym: "y ∉ ptr_span mp" using mc by blast
          have "heap_typing ?T y = heap_typing t y" by (rule lframe_typing_out[OF lr ym])
          also have "… = heap_typing ?S y" using ty y by blast
          also have "… = heap_typing u y" using tyc1 y by blast
          finally show "heap_typing ?T y = heap_typing u y" .
        qed
        have hT: "heap_w8 ?T cv = heap_w8 t cv" using ev_lframe_w8[OF lr, of cv] mc by (simp add: Int_commute)
        have RT: "∀ss'. sr.simp_rep t q ss' ⟶ sr.simp_rep ?T q ss'"
          using sr.simp_rep_frame[OF _ lr] dmt by (simp add: Int_commute)
        have eT: "sr.ssfp ?T q = sr.ssfp t q" using WR by simp
        have rv: "∀i<1. root_ptr_valid (heap_typing t) (mp +⇩p int i)" using rvt by simp
        show ?case
          using rv WR kT' cpT cnT tyT hT RT eT 1 cp1 cn1 by (auto 0 4)
      qed
    qed
    done
  show ?thesis
    unfolding ev_abody_eq
    supply CELL[THEN runs_to_weaken, runs_to_vcg]
    apply runs_to_vcg
    apply (all ‹(rule cref.rep_valid, assumption)?›)
    apply blast+
    done
qed


section ‹Relations of the resolvent loop›

text ‹Backward-subsumption freedom relative to the start ‹ss0›: a clause
  live now was live at ‹ss0› or has no literal false on the trail of ‹ss0›.›
definition rbf :: "sst ⇒ sst ⇒ bool" where
  "rbf ss0 ss ⟷ s_subsumption_lim ss = s_subsumption_lim ss0 ∧
     (∀r. slive ss r ⟶ slive ss0 r ∨ (∀l∈set (clits (sb ss) r). lit_neg l ∉ set (trail (sb ss0))))"

text ‹What the resolvent loop keeps relative to its start ‹ss0› (transitive
  through ok states).›
definition rch :: "sst ⇒ sst ⇒ bool" where
  "rch ss0 ss ⟷ tlim (sb ss) = [] ∧ s_use_rcheck ss = s_use_rcheck ss0 ∧
     s_ecl ss = s_ecl ss0 ∧ s_elim ss = s_elim ss0 ∧ s_frozen ss = s_frozen ss0 ∧ nv (sb ss) = nv (sb ss0) ∧
     lrn (sb ss) = lrn (sb ss0) ∧ prefix (trail (sb ss0)) (trail (sb ss)) ∧ s_tmpunit ss = s_tmpunit ss0 ∧
     (qnt ss0 ⟶ qnt ss) ∧ hooks (sb ss) = hooks (sb ss0) ∧ cfg (sb ss) = cfg (sb ss0) ∧ dec (sb ss) = dec (sb ss0) ∧
     asm (sb ss) = asm (sb ss0) ∧ s_use_elim ss = s_use_elim ss0 ∧ s_use_asymm ss = s_use_asymm ss0 ∧ s_use_simp ss = s_use_simp ss0 ∧
     s_bwd_assigns ss = s_bwd_assigns ss0 ∧
     (ok (sb ss) ⟶ qh (sb ss0) = length (trail (sb ss0)) ⟶ qh (sb ss) = length (trail (sb ss))) ∧
     length (s_occ ss) = length (s_occ ss0) ∧
     (∀r∈arefs (ar (sb ss0)). r ∈ arefs (ar (sb ss)) ∧ mset (clits (sb ss) r) = mset (clits (sb ss0) r)) ∧
     rbf ss0 ss"

lemma rch_refl: "tlim (sb ss) = [] ⟹ rch ss ss"
  by (simp add: rch_def rbf_def)

lemma rbf_step:
  assumes c: "rbf ss0 ss1" and b: "sabf ss1 ss2" and pf: "prefix (trail (sb ss0)) (trail (sb ss1))"
    and ar: "∀r∈arefs (ar (sb ss1)). r ∈ arefs (ar (sb ss2)) ∧ mset (clits (sb ss2) r) = mset (clits (sb ss1) r)"
  shows "rbf ss0 ss2"
  unfolding rbf_def
proof (intro conjI allI impI)
  show "s_subsumption_lim ss2 = s_subsumption_lim ss0" using c b by (simp add: rbf_def sabf_def)
  fix r assume l2: "slive ss2 r"
  have tr: "set (trail (sb ss0)) ⊆ set (trail (sb ss1))" using pf by (metis prefix_def set_append Un_upper1)
  show "slive ss0 r ∨ (∀l∈set (clits (sb ss2) r). lit_neg l ∉ set (trail (sb ss0)))"
  proof (cases "slive ss1 r")
    case True
    have ra: "r ∈ arefs (ar (sb ss1))" using True by (simp add: slive_def alive_def)
    have se: "set (clits (sb ss2) r) = set (clits (sb ss1) r)" using ar ra by (metis set_mset_mset)
    show ?thesis using c True se by (auto simp: rbf_def)
  next
    case False
    then show ?thesis using b l2 tr by (auto simp: sabf_def)
  qed
qed

lemma rch_step:
  assumes c: "rch ss0 ss1" and o: "ok (sb ss1)" and st: "rstep C ss1 ss2"
    and w: "simp_wf_full H F R X Z ss1"
  shows "rch ss0 ss2"
proof -
  have tu: "s_use_simp ss1 ⟹ s_tmpunit ss1 ∈ arefs (ar (sb ss1))" by (rule tmpunit_aref[OF w])
  have q: "qnt ss1 ⟹ qnt ss2"
    using sacfr_tmpunit[of ss1 ss2] st tu by (auto simp: rstep_def qnt_def)
  have bf: "rbf ss0 ss2"
    by (rule rbf_step[of ss0 ss1 ss2]) (use c st in ‹simp_all add: rch_def rstep_def sakeep_def sacoc_def›)
  show ?thesis
    using c o st q bf unfolding rch_def rstep_def sacfr_def sakeep_def sacoc_def
    by (auto intro: prefix_order.trans)
qed

text ‹The pairs of the resolvent double loop done before ‹(i, j)›.›
definition dn :: "32 word list ⇒ 32 word list ⇒ nat ⇒ nat ⇒ (32 word × 32 word) set" where
  "dn P N i j = {(P ! i', N ! j') | i' j'. i' < length P ∧ j' < length N ∧ (i' < i ∨ i' = i ∧ j' < j)}"

lemma dn_0: "dn P N 0 0 = {}"
  by (simp add: dn_def)

lemma dn_step: "i < length P ⟹ j < length N ⟹ dn P N i (Suc j) = insert (P ! i, N ! j) (dn P N i j)"
  unfolding dn_def by (auto simp: less_Suc_eq)

lemma dn_next: "dn P N i (length N) = dn P N (Suc i) 0"
  unfolding dn_def by (auto simp: less_Suc_eq)

lemma dn_all: "dn P N (length P) 0 = set P × set N"
  unfolding dn_def by (auto simp: in_set_conv_nth; blast)

text ‹The resolvents ‹Cs› cover exactly the non-tautological merges of the
  pairs in ‹D› (up to literal sets), merges taken on the literals ‹cl›.›
definition rcov :: "nat ⇒ (32 word ⇒ lit list) ⇒ (32 word × 32 word) set ⇒ lit list list ⇒ bool" where
  "rcov v lc D Cs ⟷ (∀C∈set Cs. ∃(a, b)∈D. ∃r. merge v (lc a) (lc b) = Some r ∧ set C = set r) ∧
     (∀(a, b)∈D. ∀r. merge v (lc a) (lc b) = Some r ⟶ (∃C∈set Cs. set C = set r))"

lemma rcov_0: "rcov v lc {} []"
  by (simp add: rcov_def)

lemma rres_base:
  assumes d: "distinct (map lit_var (lc a))" "distinct (map lit_var (lc b))"
    and ok: "∀x∈set (lc a). lit_ok x" "∀x∈set (lc b). lit_ok x"
    and ma: "mset A = mset (lc a)" and mb: "mset B = mset (lc b)"
    and rr: "rres v A B Cs" and c: "rcov v lc D Cs0"
  shows "rcov v lc (insert (a, b) D) (Cs0 @ Cs)"
proof -
  note M = merge_mset_cong[OF d ok ma mb]
  have 1: "∀C∈set Cs. ∃r. merge v (lc a) (lc b) = Some r ∧ set C = set r"
    using rr M(3) by (auto simp: rres_def)
  have 2: "∀r. merge v (lc a) (lc b) = Some r ⟶ (∃C∈set Cs. set C = set r)"
    using rr M(1,2) by (auto simp: rres_def)
  have c1: "∀C∈set Cs0. ∃(a', b')∈D. ∃r. merge v (lc a') (lc b') = Some r ∧ set C = set r"
    and c2: "∀(a', b')∈D. ∀r. merge v (lc a') (lc b') = Some r ⟶ (∃C∈set Cs0. set C = set r)"
    using c unfolding rcov_def by blast+
  have A: "∀C∈set (Cs0 @ Cs). ∃(a', b')∈insert (a, b) D. ∃r. merge v (lc a') (lc b') = Some r ∧ set C = set r"
  proof
    fix C assume "C ∈ set (Cs0 @ Cs)"
    then consider "C ∈ set Cs0" | "C ∈ set Cs" by auto
    then show "∃(a', b')∈insert (a, b) D. ∃r. merge v (lc a') (lc b') = Some r ∧ set C = set r"
    proof cases
      case 1 then obtain p where "p ∈ D" "case p of (a', b') ⇒ ∃r. merge v (lc a') (lc b') = Some r ∧ set C = set r"
        using c1 by blast
      then show ?thesis by blast
    next
      case 2 then show ?thesis using 1 by blast
    qed
  qed
  have B: "∀(a', b')∈insert (a, b) D. ∀r. merge v (lc a') (lc b') = Some r ⟶ (∃C∈set (Cs0 @ Cs). set C = set r)"
  proof
    fix p assume p: "p ∈ insert (a, b) D"
    obtain a' b' where pe: "p = (a', b')" by (cases p)
    show "case p of (a', b') ⇒ ∀r. merge v (lc a') (lc b') = Some r ⟶ (∃C∈set (Cs0 @ Cs). set C = set r)"
    proof (cases "p = (a, b)")
      case True then show ?thesis using 2 by auto
    next
      case False then have d: "(a', b') ∈ D" using p pe by auto
      have "∀r. merge v (lc a') (lc b') = Some r ⟶ (∃C∈set Cs0. set C = set r)" using c2 d by fastforce
      then show ?thesis using pe by auto
    qed
  qed
  show ?thesis unfolding rcov_def using A B by blast
qed

lemma dn_sub: "dn P N i j ⊆ set P × set N"
  unfolding dn_def by auto

text ‹The frame of the resolvent loop (start ‹u0›).›
definition rfr :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ MsCRefVec_C ptr ⇒ MsCRefVec_C ptr ⇒
    32 word list ⇒ 32 word list ⇒ 8 word ptr ⇒ lifted_globals ⇒ bool" where
  "rfr q inz u0 pp nn P N cv t ⟷ okeep q inz t ∧ nstep q (ptr_span cv) u0 t ∧
     (∀y∈ptr_span cv. heap_typing t y = heap_typing u0 y) ∧ root_ptr_valid (heap_typing t) cv ∧
     ptr_span cv ∩ sr.ssfp t q = {} ∧ cref.rep t pp P ∧ cref.rep t nn N ∧
     cref.fp t pp = cref.fp u0 pp ∧ cref.fp t nn = cref.fp u0 nn ∧
     cref.fp t pp ∩ (sr.ssfp t q ∪ ptr_span cv) = {} ∧ cref.fp t nn ∩ (sr.ssfp t q ∪ ptr_span cv) = {}"

lemma rfr_step:
  fixes cv :: "8 word ptr"
  assumes F: "rfr q inz u0 pp nn P N cv t" and k: "okeep q inz t'" and st: "nstep q (ptr_span cv) t t'"
    and ty: "∀y∈ptr_span cv. heap_typing t' y = heap_typing t y"
    and c: "cref.rep t' pp P" "cref.rep t' nn N" "cref.fp t' pp = cref.fp t pp" "cref.fp t' nn = cref.fp t nn"
    and d: "cref.fp t' pp ∩ sr.ssfp t' q = {}" "cref.fp t' nn ∩ sr.ssfp t' q = {}"
  shows "rfr q inz u0 pp nn P N cv t'"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have rc: "root_ptr_valid (heap_typing t) cv" and dc: "ptr_span cv ∩ sr.ssfp t q = {}" using F by (simp_all add: rfr_def)
  have cvo: "∀a∈ptr_span cv. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using dc root_ptr_valid_typed[OF rc] root_valid_not_stack_free[OF rc nsb] by blast
  have n: "nstep q (ptr_span cv) u0 t'" by (rule ev_nstep_trans[OF _ st cvo]) (use F in ‹simp add: rfr_def›)
  have dc': "ptr_span cv ∩ sr.ssfp t' q = {}" using nstep_avoid[OF st cvo] by blast
  have rc': "root_ptr_valid (heap_typing t') cv" by (rule root_ptr_valid_cong[OF rc]) (use ty in simp)
  show ?thesis using F k n ty dc' rc' c d unfolding rfr_def by auto
qed

text ‹The abstract state of the resolvent loop: the current formula with
  resolvents ‹Cs› covering the done pairs ‹D›, the chain from the start, and
  the occurrence lists of variables outside the resolvents unchanged.›
definition rok :: "64 word ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ formula ⇒ nat ⇒ sst ⇒
    (32 word × 32 word) set ⇒ sst ⇒ bool" where
  "rok H R X Z G0 v ss0 D ss ⟷ (∃Cs. simp_wf_full H (G0 @ Cs) R X Z ss ∧ rcov v (clits (sb ss0)) D Cs ∧
     (∀w<length (s_occ ss0). (∀C∈set Cs. w ∉ lit_var ` set C) ⟶ s_occ ss ! w = s_occ ss0 ! w)) ∧ rch ss0 ss"

lemma rok_0: "simp_wf_full H G0 R X Z ss0 ⟹ tlim (sb ss0) = [] ⟹ rok H R X Z G0 v ss0 {} ss0"
  unfolding rok_def using rcov_0 rch_refl by (metis append_Nil2 empty_iff list.set(1))

text ‹One step of the inner resolvent loop on the abstract state.›
lemma ev_rstep:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and CK: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss0)) ∧ distinct (map lit_var (clits (sb ss0) x)) ∧
                (∀l∈set (clits (sb ss0) x). lit_ok l ∧ 0 ≤ l)"
    and l00: "lrn (sb ss0) = []" and nrc0: "¬ s_use_rcheck ss0"
    and v: "0 ≤ var" "var < 2^31" and i: "unat i < length P" and j: "unat j < length N"
    and F: "rfr q inz u0 pp nn P N cv t" and r: "sr.simp_rep t q ss"
    and A: "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) (unat j)) ss" and okc: "ok (sb ss)" and hc: "heap_w8 t cv ≠ 0"
  shows "ev_abody q (bp q) pp nn var cv i j ∙ t ⦃λres t'. rfr q inz u0 pp nn P N cv t' ∧ (∃ss'. sr.simp_rep t' q ss' ∧
     (res = Exn (Inl (Inr ())) ∨
      (res = Result (j + 1) ∧ rok H R X Z G0 (nat var) ss0 (dn P N (unat i) (Suc (unat j))) ss' ∧ ok (sb ss') ∧
         heap_w8 t' cv ≠ 0) ∨
      (res = Exn (Inr ()) ∧ (∃D. D ⊆ set P × set N ∧ rok H R X Z G0 (nat var) ss0 D ss') ∧ ¬ ok (sb ss') ∧
         heap_w8 t' cv = 0)))⦄"
proof -
  obtain Cs where w: "simp_wf_full H (G0 @ Cs) R X Z ss" and cov: "rcov (nat var) (clits (sb ss0)) (dn P N (unat i) (unat j)) Cs"
      and oc: "∀w<length (s_occ ss0). (∀C∈set Cs. w ∉ lit_var ` set C) ⟶ s_occ ss ! w = s_occ ss0 ! w"
      and ch: "rch ss0 ss"
    using A unfolding rok_def by blast
  have d0: "tlim (sb ss) = []" and nrc: "¬ s_use_rcheck ss" and l0: "lrn (sb ss) = []"
    using ch nrc0 l00 by (simp_all add: rch_def)
  have aw: "arena_wf' (ar (sb ss))" by (rule simp_wf_occ_arena_wf[OF simp_wf_fullD(1)[OF w]])
  have pi: "P ! unat i ∈ set P" and nj: "N ! unat j ∈ set N" using i j by simp_all
  have MS: "mset (clits (sb ss) x) = mset (clits (sb ss0) x)" "x ∈ arefs (ar (sb ss))" if "x ∈ set P ∪ set N" for x
    using ch CK that unfolding rch_def by blast+
  have SE: "set (clits (sb ss) x) = set (clits (sb ss0) x)" if "x ∈ set P ∪ set N" for x
    using MS(1)[OF that] by (metis set_mset_mset)
  have Pa: "P ! unat i ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (P ! unat i)). 0 ≤ l"
    using MS(2)[of "P ! unat i"] SE[of "P ! unat i"] CK pi by auto
  have Na: "N ! unat j ∈ arefs (ar (sb ss))" "∀l∈set (clits (sb ss) (N ! unat j)). 0 ≤ l"
    using MS(2)[of "N ! unat j"] SE[of "N ! unat j"] CK nj by auto
  have cp: "cref.rep t pp P" "cref.rep t nn N" and dpp: "cref.fp t pp ∩ (sr.ssfp t q ∪ ptr_span cv) = {}"
    and dnn: "cref.fp t nn ∩ (sr.ssfp t q ∪ ptr_span cv) = {}" and kt: "okeep q inz t"
    and rc: "root_ptr_valid (heap_typing t) cv" and dc: "ptr_span cv ∩ sr.ssfp t q = {}"
    using F unfolding rfr_def by blast+
  note AB = ev_abody_spec[OF OH ed r kt w d0 nrc l0 okc hc aw cp dpp dnn i j Pa Na v rc dc]
  show ?thesis
  proof (rule runs_to_weaken[OF AB], goal_cases)
    case (1 res t')
    have F': "rfr q inz u0 pp nn P N cv t'"
      by (rule rfr_step[OF F]) (use 1 in blast)+
    obtain ss' where r': "sr.simp_rep t' q ss'" and D: "res = Exn (Inl (Inr ())) ∨
        ((res = Result (j + 1) ∨ res = Exn (Inr ())) ∧
         (∃Cs'. rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) Cs' ∧
               simp_wf_full H ((G0 @ Cs) @ Cs') R X Z ss' ∧ rstep (concat Cs') ss ss') ∧
         (heap_w8 t' cv ≠ 0 ⟷ ok (sb ss')) ∧ (res = Result (j + 1) ⟷ ok (sb ss')))"
      using 1 by blast
    show ?case
    proof (cases "res = Exn (Inl (Inr ()))")
      case True then show ?thesis using F' r' by blast
    next
      case False
      then obtain Cs' where rr: "rres (nat var) (clits (sb ss) (P ! unat i)) (clits (sb ss) (N ! unat j)) Cs'"
          and w': "simp_wf_full H (G0 @ (Cs @ Cs')) R X Z ss'" and st: "rstep (concat Cs') ss ss'"
          and h: "heap_w8 t' cv ≠ 0 ⟷ ok (sb ss')" and rs: "res = Result (j + 1) ∨ res = Exn (Inr ())"
          and ro: "res = Result (j + 1) ⟷ ok (sb ss')"
        using D by auto
      have cov': "rcov (nat var) (clits (sb ss0)) (insert (P ! unat i, N ! unat j) (dn P N (unat i) (unat j))) (Cs @ Cs')"
        by (rule rres_base[OF _ _ _ _ MS(1) MS(1) rr cov]) (use CK pi nj in auto)
      have ch': "rch ss0 ss'" by (rule rch_step[OF ch okc st w])
      have oc': "∀w<length (s_occ ss0). (∀C∈set (Cs @ Cs'). w ∉ lit_var ` set C) ⟶ s_occ ss' ! w = s_occ ss0 ! w"
      proof (intro allI impI)
        fix w assume wl: "w < length (s_occ ss0)" and nw: "∀C∈set (Cs @ Cs'). w ∉ lit_var ` set C"
        have l: "length (s_occ ss) = length (s_occ ss0)" using ch by (simp add: rch_def)
        have sc: "sacoc (concat Cs') ss ss'" using st by (simp add: rstep_def)
        have nc: "w ∉ lit_var ` set (concat Cs')" using nw by auto
        have "s_occ ss' ! w = s_occ ss ! w" using sc wl l nc unfolding sacoc_def by auto
        then show "s_occ ss' ! w = s_occ ss0 ! w" using oc wl nw by simp
      qed
      have A': "rok H R X Z G0 (nat var) ss0 (insert (P ! unat i, N ! unat j) (dn P N (unat i) (unat j))) ss'"
        unfolding rok_def using w' cov' oc' ch' by blast
      have ds: "insert (P ! unat i, N ! unat j) (dn P N (unat i) (unat j)) ⊆ set P × set N"
        using dn_sub pi nj by blast
      from rs show ?thesis
      proof
        assume e: "res = Result (j + 1)"
        then show ?thesis using A' ro h F' r' dn_step[OF i j] by auto
      next
        assume e: "res = Exn (Inr ())"
        then have "¬ ok (sb ss')" "heap_w8 t' cv = 0" using ro h by auto
        then show ?thesis using A' ds e F' r' by blast
      qed
    qed
  qed
qed

lemma ev_word_suc: "(j::64 word) < x ⟹ unat (j + 1) = Suc (unat j)"
  by (metis less_is_non_zero_p1 unatSuc2)

text ‹The inner resolvent loop (over ‹negative›) for a fixed ‹i›.›
lemma ev_rinner:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and CK: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss0)) ∧ distinct (map lit_var (clits (sb ss0) x)) ∧
                (∀l∈set (clits (sb ss0) x). lit_ok l ∧ 0 ≤ l)"
    and l00: "lrn (sb ss0) = []" and nrc0: "¬ s_use_rcheck ss0"
    and v: "0 ≤ var" "var < 2^31" and i: "unat i < length P"
    and F0: "rfr q inz u0 pp nn P N cv u" and r0: "sr.simp_rep u q ss"
    and A0: "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) 0) ss" and ok0: "ok (sb ss)" and h0: "heap_w8 u cv ≠ 0"
  shows "whileLoop (λj s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn)) (ev_abody q (bp q) pp nn var cv i) 0 ∙ u
    ⦃λres t. rfr q inz u0 pp nn P N cv t ∧ (∃ss'. sr.simp_rep t q ss' ∧
       ((∃j. res = Result j ∧ rok H R X Z G0 (nat var) ss0 (dn P N (Suc (unat i)) 0) ss' ∧ ok (sb ss') ∧
             heap_w8 t cv ≠ 0) ∨
        (res = Exn (Inr ()) ∧ (∃D. D ⊆ set P × set N ∧ rok H R X Z G0 (nat var) ss0 D ss') ∧ ¬ ok (sb ss') ∧
             heap_w8 t cv = 0) ∨
        res = Exn (Inl (Inr ()))))⦄"
proof -
  have LN: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t nn)) = length N" if "rfr q inz u0 pp nn P N cv t" for t
    using cref.rep_len[of t nn N] that by (simp add: rfr_def)
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(j, _). length N - unat j)" and
       I = "λr t. rfr q inz u0 pp nn P N cv t ∧ (∃ss'. sr.simp_rep t q ss' ∧
         ((∃j. r = Result j ∧ unat j ≤ length N ∧ rok H R X Z G0 (nat var) ss0 (dn P N (unat i) (unat j)) ss' ∧
               ok (sb ss') ∧ heap_w8 t cv ≠ 0) ∨
          (r = Exn (Inr ()) ∧ (∃D. D ⊆ set P × set N ∧ rok H R X Z G0 (nat var) ss0 D ss') ∧ ¬ ok (sb ss') ∧
               heap_w8 t cv = 0) ∨
          r = Exn (Inl (Inr ()))))"])
    subgoal by simp
    subgoal using F0 r0 A0 ok0 h0 by auto
    subgoal premises PR for j t
    proof -
      have F: "rfr q inz u0 pp nn P N cv t" using PR(2) by simp
      have le: "length N ≤ unat j" using PR(1) LN[OF F] by (simp add: word_less_nat_alt)
      obtain ss' where "sr.simp_rep t q ss'" "unat j ≤ length N" "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) (unat j)) ss'"
          "ok (sb ss')" "heap_w8 t cv ≠ 0"
        using PR(2) by auto
      then show ?thesis using F le dn_next[of P N "unat i"] by (auto simp: le_antisym)
    qed
    subgoal by auto
    subgoal premises PS for j t
    proof -
      have F: "rfr q inz u0 pp nn P N cv t" using PS(2) by simp
      have lt: "unat j < length N" using PS(1) LN[OF F] by (simp add: word_less_nat_alt)
      obtain ss' where r: "sr.simp_rep t q ss'" and A: "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) (unat j)) ss'"
          and ok: "ok (sb ss')" and h: "heap_w8 t cv ≠ 0"
        using PS(2) by auto
      have js: "unat (j + 1) = Suc (unat j)" by (rule ev_word_suc[OF PS(1)])
      show ?thesis
        apply (rule runs_to_weaken[OF ev_rstep[OF OH ed CK l00 nrc0 v i lt F r A ok h]])
        using js lt by (auto simp: Suc_le_eq)
    qed
    done
qed

text ‹The resolvent double loop (C lines 707-722).›
theorem ev_rloop:
  fixes inz :: lifted_globals and cv :: "8 word ptr"
  assumes OH: "ocp_hyp q" and ed: "elim_fn_distinct"
    and CK: "∀x∈set P ∪ set N. x ∈ arefs (ar (sb ss0)) ∧ distinct (map lit_var (clits (sb ss0) x)) ∧
                (∀l∈set (clits (sb ss0) x). lit_ok l ∧ 0 ≤ l)"
    and l00: "lrn (sb ss0) = []" and nrc0: "¬ s_use_rcheck ss0"
    and v: "0 ≤ var" "var < 2^31"
    and F0: "rfr q inz u0 pp nn P N cv u" and r0: "sr.simp_rep u q ss"
    and A0: "rok H R X Z G0 (nat var) ss0 {} ss" and ok0: "ok (sb ss)" and h0: "heap_w8 u cv ≠ 0"
  shows "whileLoop (λi s. i < MsCRefVec_C.size_C (heap_MsCRefVec_C s pp))
    (λi. do {
       guard (λs. IS_VALID(MsCRefVec_C) s nn);
       j ← whileLoop (λj s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s nn)) (ev_abody q (bp q) pp nn var cv i) 0;
       liftE (do { guard (λs. IS_VALID(MsCRefVec_C) s pp); return (i + 1) })
     }) 0 ∙ u
    ⦃λres t. rfr q inz u0 pp nn P N cv t ∧ (∃ss'. sr.simp_rep t q ss' ∧
       ((∃i. res = Result i ∧ rok H R X Z G0 (nat var) ss0 (set P × set N) ss' ∧ ok (sb ss') ∧ heap_w8 t cv ≠ 0) ∨
        (res = Exn (Inr ()) ∧ (∃D. D ⊆ set P × set N ∧ rok H R X Z G0 (nat var) ss0 D ss') ∧ ¬ ok (sb ss') ∧
             heap_w8 t cv = 0) ∨
        res = Exn (Inl (Inr ()))))⦄"
proof -
  have LP: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t pp)) = length P" if "rfr q inz u0 pp nn P N cv t" for t
    using cref.rep_len[of t pp P] that by (simp add: rfr_def)
  show ?thesis
    apply (rule runs_to_whileLoop[where R = "measure (λ(i, _). length P - unat i)" and
       I = "λr t. rfr q inz u0 pp nn P N cv t ∧ (∃ss'. sr.simp_rep t q ss' ∧
         ((∃i. r = Result i ∧ unat i ≤ length P ∧ rok H R X Z G0 (nat var) ss0 (dn P N (unat i) 0) ss' ∧
               ok (sb ss') ∧ heap_w8 t cv ≠ 0) ∨
          (r = Exn (Inr ()) ∧ (∃D. D ⊆ set P × set N ∧ rok H R X Z G0 (nat var) ss0 D ss') ∧ ¬ ok (sb ss') ∧
               heap_w8 t cv = 0) ∨
          r = Exn (Inl (Inr ()))))"])
    subgoal by simp
    subgoal using F0 r0 A0 ok0 h0 dn_0 by auto
    subgoal premises PR for i t
    proof -
      have F: "rfr q inz u0 pp nn P N cv t" using PR(2) by simp
      have le: "length P ≤ unat i" using PR(1) LP[OF F] by (simp add: word_less_nat_alt)
      obtain ss' where "sr.simp_rep t q ss'" "unat i ≤ length P" "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) 0) ss'"
          "ok (sb ss')" "heap_w8 t cv ≠ 0"
        using PR(2) by auto
      then show ?thesis using F le dn_all[of P N] by (auto simp: le_antisym)
    qed
    subgoal by auto
    subgoal premises PS for i t
    proof -
      have F: "rfr q inz u0 pp nn P N cv t" using PS(2) by simp
      have lt: "unat i < length P" using PS(1) LP[OF F] by (simp add: word_less_nat_alt)
      obtain ss' where r: "sr.simp_rep t q ss'" and A: "rok H R X Z G0 (nat var) ss0 (dn P N (unat i) 0) ss'"
          and ok: "ok (sb ss')" and h: "heap_w8 t cv ≠ 0"
        using PS(2) by auto
      have isu: "unat (i + 1) = Suc (unat i)" by (rule ev_word_suc[OF PS(1)])
      have vn: "IS_VALID(MsCRefVec_C) t nn" using F cref.rep_valid by (auto simp: rfr_def)
      note IN = ev_rinner[OF OH ed CK l00 nrc0 v lt F r A ok h]
      show ?thesis
        supply IN[THEN runs_to_weaken, runs_to_vcg]
        apply runs_to_vcg
        using vn apply simp
        subgoal for t' ss'' by (auto simp: rfr_def intro: cref.rep_valid)
        using isu lt by auto
    qed
    done
qed

end
