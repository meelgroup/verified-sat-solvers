(* The simplifier-phase invariant with the occurrence-list side conditions
   (isabelle/SIMP_PLAN.md WP4/WP5).

   simp_wf_occ H F R X Z S = Simp_State.simp_wf H F R X Z S (swf of the
   base, simp_inv, the dummy-unit facts) plus, while simplification is on,
   occ_ext X S:
     (a) no occurrence list contains the dummy unit (X) or a learnt clause;
     (b) every dirty_occ entry is a variable (0 ≤ d < nv);
     (c) frozen/eliminated cover all variables (nv ≤ their lengths),
   and, in every phase, slen_ok S (frozen/eliminated have exactly nv
   entries); this is what Simp_Occ.ca_ok needs beyond occ_inv, and what the
   mark/liveness agreement swf_occ_keep_slive needs.

   Contents: simp_wf_occ ⟹ ca_ok, cread_ok; preservation of occ_ext by the
   occurrence effects of Simp_Occ and by the list shapes of the pure steps of
   Simp_Steps (occ_add, occ_remove, occ_strengthen, occ_clean, occ_clear,
   occ_rename, occ_new_var); a frame lemma for steps that leave the
   occurrence data, lrn and the variable count alone; preservation of the
   whole simp_wf_occ by clean_occ_eff, occ_clean_all_eff and smudge_eff, and
   corollaries for the C specs of Simp_Occ. *)
theory Simp_Wf
  imports Simp_Occ
begin

section ‹The extension›

definition occ_refs_ok :: "32 word set ⇒ 32 word set ⇒ (32 word list × bool) list ⇒ bool" where
  "occ_refs_ok X L OC ⟷ (∀v<length OC. ∀r∈set (fst (OC ! v)). r ∉ X ∧ r ∉ L)"

definition dirty_ok :: "nat ⇒ int list ⇒ bool" where
  "dirty_ok n D ⟷ (∀d∈set D. 0 ≤ d ∧ nat d < n)"

definition occ_ext :: "32 word set ⇒ sst ⇒ bool" where
  "occ_ext X S ⟷ occ_refs_ok X (set (lrn (sb S))) (s_occ S) ∧ dirty_ok (nv (sb S)) (s_dirty_occ S) ∧
                 nv (sb S) ≤ length (s_frozen S) ∧ nv (sb S) ≤ length (s_elim S)"

text ‹‹frozen›/‹eliminated› have one entry per variable (‹ms_simp_new_var›
  pushes to both whenever the base gains a variable), in every phase.›
definition slen_ok :: "sst ⇒ bool" where
  "slen_ok S ⟷ length (s_frozen S) = nv (sb S) ∧ length (s_elim S) = nv (sb S)"

definition simp_wf_occ :: "64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "simp_wf_occ H F R X Z S ⟷ simp_wf H F R X Z S ∧ slen_ok S ∧ (s_use_simp S ⟶ occ_ext X S)"

lemma simp_wf_occD:
  assumes "simp_wf_occ H F R X Z S"
  shows "simp_wf H F R X Z S" "swf H R X Z (sb S)" "s_use_simp S ⟹ occ_ext X S"
    "s_use_simp S ⟹ occ_inv S" "slen_ok S"
  using assms simp_wfD(1,2)[of H F R X Z S] by (auto simp: simp_wf_occ_def simp_inv_def)

section ‹What the C specs need›

lemma simp_wf_occ_cread_ok: "simp_wf_occ H F R X Z S ⟹ cread_ok (sb S)"
  using simp_wf_occD(2) swfD(6) arena_wf'_cread_ok by (fastforce simp: SW5_def)

lemma simp_wf_occ_ca_ok:
  assumes w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S" and nf: "¬ failed (sb S)"
  shows "ca_ok S"
proof -
  have e: "occ_ext X S" and o: "occ_inv S" using simp_wf_occD(3,4)[OF w u] by simp_all
  note O = occ_okD[OF o[unfolded occ_inv_def]]
  have A: "svar_ok S d ∧ nat d < length (s_occ S)" if d: "d ∈ set (s_dirty_occ S)" for d
  proof -
    have "0 ≤ d" "nat d < nv (sb S)" using e d by (auto simp: occ_ext_def dirty_ok_def)
    then show ?thesis using e nf O(1) by (auto simp: svar_ok_def occ_ext_def)
  qed
  have B: "x ∈ arefs (ar (sb S))" if "n < length (s_occ S)" "x ∈ set (fst (s_occ S ! n))" for n x
    using that O(1) O(5) by auto
  show ?thesis unfolding ca_ok_def using A B simp_wf_occ_cread_ok[OF w] by blast
qed

section ‹List shapes of the occurrence steps›

lemma occ_refs_ok_sub:
  assumes "occ_refs_ok X L OC" "length OC' = length OC"
    "∀v<length OC. set (fst (OC' ! v)) ⊆ set (fst (OC ! v))" "L' ⊆ L"
  shows "occ_refs_ok X L' OC'"
  unfolding occ_refs_ok_def
proof (intro allI impI ballI)
  fix v x assume v: "v < length OC'" and x: "x ∈ set (fst (OC' ! v))"
  have "x ∈ set (fst (OC ! v))" using assms(3) v x assms(2) by auto
  then show "x ∉ X ∧ x ∉ L'" using assms(1,4) v assms(2) unfolding occ_refs_ok_def by auto
qed

text ‹‹occ_add›: a new reference appended to some lists.›
lemma occ_refs_ok_add:
  assumes "occ_refs_ok X L OC" "length OC' = length OC" "r ∉ X" "r ∉ L'" "L' ⊆ L"
    "∀v<length OC. set (fst (OC' ! v)) ⊆ set (fst (OC ! v)) ∪ {r}"
  shows "occ_refs_ok X L' OC'"
  unfolding occ_refs_ok_def
proof (intro allI impI ballI)
  fix v x assume v: "v < length OC'" and x: "x ∈ set (fst (OC' ! v))"
  have "x ∈ set (fst (OC ! v)) ∨ x = r" using assms(6) v x assms(2) by auto
  then show "x ∉ X ∧ x ∉ L'" using assms(1,3,4,5) v assms(2) unfolding occ_refs_ok_def by auto
qed

text ‹‹occ_rename›: references renamed by ‹f›.›
lemma occ_refs_ok_rename:
  assumes "∀v<length OC. ∀r∈set (fst (OC ! v)). f r ∉ X' ∧ f r ∉ L'"
  shows "occ_refs_ok X' L' (map (λ(rs, d). (map f rs, d)) OC)"
  using assms unfolding occ_refs_ok_def by (auto simp: case_prod_beta)

text ‹‹occ_new_var›.›
lemma occ_refs_ok_new_var: "occ_refs_ok X L OC ⟹ occ_refs_ok X L (OC @ [([], False)])"
  unfolding occ_refs_ok_def by (auto simp: nth_append)

lemma dirty_ok_mono: "dirty_ok n D ⟹ n ≤ m ⟹ set D' ⊆ set D ⟹ dirty_ok m D'"
  unfolding dirty_ok_def by force

lemma dirty_ok_app: "dirty_ok n D ⟹ 0 ≤ d ⟹ nat d < n ⟹ dirty_ok n (D @ [d])"
  unfolding dirty_ok_def by auto

lemma dirty_ok_nil[simp]: "dirty_ok n []"
  by (simp add: dirty_ok_def)

text ‹Frame: a step that keeps the occurrence data and does not add learnt
  clauses or remove variables keeps ‹occ_ext› (e.g. assignments and
  propagation, the ‹SAssign› steps).›
lemma occ_ext_frame:
  assumes "occ_ext X S" "s_occ S' = s_occ S" "s_dirty_occ S' = s_dirty_occ S"
    "set (lrn (sb S')) ⊆ set (lrn (sb S))" "nv (sb S) ≤ nv (sb S')"
    "nv (sb S') ≤ length (s_frozen S')" "nv (sb S') ≤ length (s_elim S')"
  shows "occ_ext X S'"
  using assms unfolding occ_ext_def
  by (auto intro: occ_refs_ok_sub dirty_ok_mono)

lemma occ_ext_frame_eq:
  "occ_ext X S ⟹ s_occ S' = s_occ S ⟹ s_dirty_occ S' = s_dirty_occ S ⟹ lrn (sb S') = lrn (sb S) ⟹
   nv (sb S') = nv (sb S) ⟹ s_frozen S' = s_frozen S ⟹ s_elim S' = s_elim S ⟹ occ_ext X S'"
  by (simp add: occ_ext_def)

section ‹Updates of the occurrence data›

lemma slive_dirty_upd[simp]: "slive (S⦇s_dirty_occ := d⦈) = slive S"
  by (simp add: slive_def[abs_def])

lemma sv_occ_upd[simp]: "sv (S⦇s_occ := oc, s_dirty_occ := d⦈) = sv S"
  by (simp add: sv_def scur_def slive_def[abs_def] selim_def sfroz_def sdec_def)

lemma simp_inv_occ_upd:
  assumes "simp_inv F S" "s_use_simp S ⟹ occ_inv (S⦇s_occ := oc, s_dirty_occ := d⦈)"
  shows "simp_inv F (S⦇s_occ := oc, s_dirty_occ := d⦈)"
  using assms by (simp add: simp_inv_def queue_ok_def)

lemma simp_wf_occ_upd:
  assumes w: "simp_wf_occ H F R X Z S"
    and new: "s_use_simp S ⟹ occ_inv (S⦇s_occ := oc, s_dirty_occ := d⦈) ∧ occ_ext X (S⦇s_occ := oc, s_dirty_occ := d⦈)"
  shows "simp_wf_occ H F R X Z (S⦇s_occ := oc, s_dirty_occ := d⦈)"
proof -
  have sw: "simp_wf H F R X Z S" by (rule simp_wf_occD(1)[OF w])
  have "simp_inv F (S⦇s_occ := oc, s_dirty_occ := d⦈)"
    by (rule simp_inv_occ_upd[OF simp_wfD(2)[OF sw]]) (use new in blast)
  moreover have "slen_ok S" by (rule simp_wf_occD(5)[OF w])
  ultimately show ?thesis using sw new by (simp add: simp_wf_occ_def simp_wf_def slen_ok_def)
qed

lemma upd_occ_only: "S⦇s_occ := oc⦈ = S⦇s_occ := oc, s_dirty_occ := s_dirty_occ S⦈"
  by simp

section ‹The occurrence effects of Simp_Occ›

lemma occ_ext_lenD: "occ_ext X S ⟹ occ_inv S ⟹ length (s_occ S) = nv (sb S)"
  by (simp add: occ_inv_def occ_okD(1))

lemma occ_ext_clean_occ:
  assumes "occ_ext X S" "v < length (s_occ S)"
  shows "occ_ext X (clean_occ_eff S v)"
proof -
  have "occ_refs_ok X (set (lrn (sb S))) (s_occ (clean_occ_eff S v))"
    by (rule occ_refs_ok_sub[of X "set (lrn (sb S))" "s_occ S"])
       (use assms in ‹auto simp: occ_ext_def clean_occ_eff_def nth_list_update›)
  then show ?thesis using assms(1) by (simp add: occ_ext_def clean_occ_eff_def)
qed

lemma occ_ext_remove:
  assumes "occ_ext X S" "v < length (s_occ S)"
  shows "occ_ext X (occ_remove_eff S v x)"
proof -
  have "occ_refs_ok X (set (lrn (sb S))) (s_occ (occ_remove_eff S v x))"
    by (rule occ_refs_ok_sub[of X "set (lrn (sb S))" "s_occ S"])
       (use assms in ‹auto simp: occ_ext_def occ_remove_eff_def nth_list_update dest: subsetD[OF set_remove1_subset]›)
  then show ?thesis using assms(1) by (simp add: occ_ext_def occ_remove_eff_def)
qed

lemma occ_ext_smudge:
  assumes "occ_ext X S" "v < nv (sb S)" "v < length (s_occ S)"
  shows "occ_ext X (smudge_eff S v)"
proof -
  have "occ_refs_ok X (set (lrn (sb S))) (s_occ (smudge_eff S v))"
    by (rule occ_refs_ok_sub[of X "set (lrn (sb S))" "s_occ S"])
       (use assms in ‹auto simp: occ_ext_def smudge_eff_def nth_list_update›)
  moreover have "dirty_ok (nv (sb S)) (s_dirty_occ S @ [int v])"
    using assms by (intro dirty_ok_app) (simp_all add: occ_ext_def)
  ultimately show ?thesis using assms(1) by (simp add: occ_ext_def smudge_eff_def)
qed

lemma occ_ext_clean_all:
  assumes "occ_ext X S"
  shows "occ_ext X (occ_clean_all_eff S)"
proof -
  have "occ_refs_ok X (set (lrn (sb S))) (s_occ (occ_clean_all_eff S))"
    by (rule occ_refs_ok_sub[of X "set (lrn (sb S))" "s_occ S"])
       (use assms ca_fold_sub in ‹auto simp: occ_ext_def occ_clean_all_eff_def›)
  then show ?thesis using assms(1) by (simp add: occ_ext_def occ_clean_all_eff_def)
qed

subsection ‹‹occ_ok› across the clean-all fold›

lemma occ_ok_drop_clean:
  assumes o: "occ_ok n OC L Kc P (d # E)" and d: "0 ≤ d" "nat d < n" and c: "¬ snd (OC ! nat d)"
  shows "occ_ok n OC L Kc P E"
proof -
  note O = occ_okD[OF o]
  have D: "int v ∈ set E" if v: "v < n" and sv: "snd (OC ! v)" for v
  proof -
    have "int v ∈ set (d # E)" by (rule O(9)[OF v sv])
    moreover have "int v ≠ d" using c sv d by auto
    ultimately show ?thesis by simp
  qed
  show ?thesis by (rule occ_okI[OF O(1) O(2) O(3) O(4) O(5) O(6) O(7) O(8) D])
qed

lemma occ_ok_ca_step:
  assumes o: "occ_ok n OC L Kc P (d # E)" and d: "0 ≤ d" "nat d < n"
    and k: "∀r∈set (fst (OC ! nat d)). occ_keep ss r ⟷ L r"
  shows "occ_ok n (ca_step ss OC d) L Kc P E"
proof (cases "snd (OC ! nat d)")
  case True
  have o1: "occ_ok n (OC[nat d := (filter (occ_keep ss) (fst (OC ! nat d)), False)]) L Kc P (d # E)"
    by (rule occ_clean[OF o d(2) k])
  have l: "length OC = n" using occ_okD(1)[OF o] .
  show ?thesis
    using occ_ok_drop_clean[OF o1 d] True l d(2) by (simp add: ca_step_def)
next
  case False
  then show ?thesis using occ_ok_drop_clean[OF o d False] by (simp add: ca_step_def)
qed

lemma occ_ok_ca_fold:
  assumes "occ_ok n OC L Kc P (ds @ E)" "∀d∈set ds. 0 ≤ d ∧ nat d < n"
    "∀v<n. ∀r∈set (fst (OC ! v)). occ_keep ss r ⟷ L r"
  shows "occ_ok n (foldl (ca_step ss) OC ds) L Kc P E"
  using assms
proof (induct ds arbitrary: OC)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have l: "length OC = n" using occ_okD(1)[OF Cons(2)] .
  have o1: "occ_ok n (ca_step ss OC d) L Kc P (ds @ E)"
    by (rule occ_ok_ca_step[OF Cons(2)[simplified]]) (use Cons(3,4) in auto)
  have k1: "∀v<n. ∀r∈set (fst (ca_step ss OC d ! v)). occ_keep ss r ⟷ L r"
    using Cons(4) ca_step_sub[of _ OC ss d] l by blast
  show ?case using Cons(1)[OF o1 _ k1] Cons(3) by simp
qed

section ‹‹simp_wf_occ› across the occurrence effects›

lemma simp_wf_occ_keep:
  assumes w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S" and v: "v < length (s_occ S)"
  shows "∀r∈set (fst (s_occ S ! v)). occ_keep S r ⟷ slive S r"
proof -
  have e: "occ_ext X S" and o: "occ_inv S" using simp_wf_occD(3,4)[OF w u] by simp_all
  have l: "length (s_occ S) = nv (sb S)" by (rule occ_ext_lenD[OF e o])
  show ?thesis
    using swf_occ_keep_slive[OF simp_wf_occD(2)[OF w]] occ_inv_refs[OF o, of v] e v l
    by (auto simp: occ_ext_def occ_refs_ok_def)
qed

lemma simp_wf_occ_clean_occ:
  assumes w: "simp_wf_occ H F R X Z S" and v: "v < length (s_occ S)"
  shows "simp_wf_occ H F R X Z (clean_occ_eff S v)"
proof -
  have eq: "clean_occ_eff S v = S⦇s_occ := s_occ (clean_occ_eff S v), s_dirty_occ := s_dirty_occ S⦈"
    by (simp add: clean_occ_eff_def)
  show ?thesis
    apply (subst eq, rule simp_wf_occ_upd[OF w])
    subgoal premises u
    proof -
      have e: "occ_ext X S" and o: "occ_inv S" using simp_wf_occD(3,4)[OF w u] by simp_all
      have l: "length (s_occ S) = nv (sb S)" by (rule occ_ext_lenD[OF e o])
      have "occ_inv (clean_occ_eff S v)"
        by (rule clean_occ_eff_occ_inv[OF o]) (use v l simp_wf_occ_keep[OF w u v] in simp_all)
      moreover have "occ_ext X (clean_occ_eff S v)" by (rule occ_ext_clean_occ[OF e v])
      moreover have "clean_occ_eff S v⦇s_dirty_occ := s_dirty_occ S⦈ = clean_occ_eff S v"
        by (simp add: clean_occ_eff_def)
      ultimately show ?thesis using eq by simp
    qed
    done
qed

lemma simp_wf_occ_smudge:
  assumes w: "simp_wf_occ H F R X Z S" and v: "v < nv (sb S)"
  shows "simp_wf_occ H F R X Z (smudge_eff S v)"
proof -
  have eq: "smudge_eff S v = S⦇s_occ := s_occ (smudge_eff S v), s_dirty_occ := s_dirty_occ (smudge_eff S v)⦈"
    by (simp add: smudge_eff_def)
  show ?thesis
    apply (subst eq, rule simp_wf_occ_upd[OF w])
    subgoal premises u
    proof -
      have e: "occ_ext X S" and o: "occ_inv S" using simp_wf_occD(3,4)[OF w u] by simp_all
      have l: "length (s_occ S) = nv (sb S)" by (rule occ_ext_lenD[OF e o])
      have "occ_inv (smudge_eff S v)"
        using smudge_eff_occ_ok[OF o[unfolded occ_inv_def] v] by (simp add: occ_inv_def smudge_eff_def)
      moreover have "occ_ext X (smudge_eff S v)" by (rule occ_ext_smudge[OF e v]) (use v l in simp)
      ultimately show ?thesis using eq by simp
    qed
    done
qed

lemma simp_wf_occ_clean_all:
  assumes w: "simp_wf_occ H F R X Z S"
  shows "simp_wf_occ H F R X Z (occ_clean_all_eff S)"
proof -
  have eq: "occ_clean_all_eff S = S⦇s_occ := s_occ (occ_clean_all_eff S), s_dirty_occ := []⦈"
    by (simp add: occ_clean_all_eff_def)
  show ?thesis
    apply (subst eq, rule simp_wf_occ_upd[OF w])
    subgoal premises u
    proof -
      have e: "occ_ext X S" and o: "occ_inv S" using simp_wf_occD(3,4)[OF w u] by simp_all
      have l: "length (s_occ S) = nv (sb S)" by (rule occ_ext_lenD[OF e o])
      have o0: "occ_ok (nv (sb S)) (s_occ S) (slive S) (clits (sb S)) (arefs (ar (sb S))) (s_dirty_occ S @ [])"
        using o by (simp add: occ_inv_def)
      have k: "∀v<nv (sb S). ∀r∈set (fst (s_occ S ! v)). occ_keep S r ⟷ slive S r"
        using simp_wf_occ_keep[OF w u] l by simp
      have "occ_ok (nv (sb S)) (foldl (ca_step S) (s_occ S) (s_dirty_occ S)) (slive S) (clits (sb S))
              (arefs (ar (sb S))) []"
        by (rule occ_ok_ca_fold[OF o0 _ k]) (use e in ‹simp add: occ_ext_def dirty_ok_def›)
      then have "occ_inv (occ_clean_all_eff S)" by (simp add: occ_inv_def occ_clean_all_eff_def)
      moreover have "occ_ext X (occ_clean_all_eff S)" by (rule occ_ext_clean_all[OF e])
      ultimately show ?thesis using eq by simp
    qed
    done
qed

section ‹The C specs keep ‹simp_wf_occ››

lemma simp_wf_occ_refs:
  assumes w: "simp_wf_occ H F R X Z S" and u: "s_use_simp S" and v: "n < length (s_occ S)"
  shows "∀x∈set (fst (s_occ S ! n)). x ∈ arefs (ar (sb S))"
proof -
  have o: "occ_inv S" using simp_wf_occD(4)[OF w u] .
  have l: "length (s_occ S) = nv (sb S)" using occ_okD(1)[OF o[unfolded occ_inv_def]] .
  show ?thesis using occ_okD(5)[OF o[unfolded occ_inv_def]] v l by auto
qed

lemma ms_simp_clean_occ'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss" and vb: "v < 2^31"
  shows "ms_simp_clean_occ' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss)
           then res = Result 1 ∧ sr.simp_rep t q (clean_occ_eff ss (nat v)) ∧
                simp_wf_occ H F R X Z (clean_occ_eff ss (nat v)) ∧ simp_step q s t
           else res = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_occ'_spec[OF r vb simp_wf_occ_cread_ok[OF w]]])
  subgoal using simp_wf_occ_refs[OF w u] by blast
  subgoal for res t using simp_wf_occ_clean_occ[OF w, of "nat v"] by (auto split: if_splits)
  done

lemma ms_simp_clean_all_occ'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss"
  shows "ms_simp_clean_all_occ' q ∙ s ⦃λres t.
           if failed (sb ss) then res = Result 0 ∧ t = s
           else res = Result 1 ∧ sr.simp_rep t q (occ_clean_all_eff ss) ∧
                simp_wf_occ H F R X Z (occ_clean_all_eff ss) ∧ simp_step q s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_clean_all_occ'_spec[OF r simp_wf_occ_ca_ok[OF w u]]])
  using simp_wf_occ_clean_all[OF w] by (auto split: if_splits)

lemma ms_simp_smudge'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and vb: "v < 2^31"
  shows "ms_simp_smudge' q v ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss) then
             (if snd (s_occ ss ! nat v) then res = Result 1 ∧ t = s
              else simp_step q s t ∧
                   ((res = Result 1 ∧ sr.simp_rep t q (smudge_eff ss (nat v)) ∧
                     simp_wf_occ H F R X Z (smudge_eff ss (nat v))) ∨
                    (res = Result 0 ∧ sr.SDead t q)))
           else res = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF ms_simp_smudge'_spec[OF r vb]])
  subgoal for res t
    using simp_wf_occ_smudge[OF w, of "nat v"] by (auto simp: svar_ok_def split: if_splits)
  done

text ‹‹simp_occ_remove› alone breaks ‹occ_ok› for a live clause (its
  variable is still in the clause); ‹occ_ok› is restored together with the
  strengthening of the clause (‹occ_remove_eff_occ_ok›).  The C spec keeps the
  base (so ‹swf›) and the occurrence side conditions.›
lemma simp_occ_remove'_wf:
  assumes r: "sr.simp_rep s q ss" and w: "simp_wf_occ H F R X Z ss" and u: "s_use_simp ss" and vb: "v < 2^31"
  shows "simp_occ_remove' q v x ∙ s ⦃λres t.
           if svar_ok ss v ∧ nat v < length (s_occ ss) ∧ x ∈ set (fst (s_occ ss ! nat v))
           then res = Result 1 ∧ sr.simp_rep t q (occ_remove_eff ss (nat v) x) ∧
                sb (occ_remove_eff ss (nat v) x) = sb ss ∧ occ_ext X (occ_remove_eff ss (nat v) x) ∧
                simp_step q s t
           else res = Result 0 ∧ sfailed q ss s t⦄"
  apply (rule runs_to_weaken[OF simp_occ_remove'_spec[OF r vb]])
  subgoal for res t
    using occ_ext_remove[OF simp_wf_occD(3)[OF w u], of "nat v" x]
    by (auto simp: occ_remove_eff_def split: if_splits)
  done

end
