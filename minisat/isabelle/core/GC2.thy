(* Layer 3 (continued): ms_solver_reloc_all, ms_solver_garbage_collect and
   ms_solver_check_garbage, composed from the relocation steps of GC.thy. *)
theory GC2
  imports GC
begin

section ‹‹ms_wrap_int› is total›

text ‹The abstraction of ‹ms_wrap_int› (two's-complement reinterpretation of a
  ‹uint32_t› as ‹int›) never fails: its guards are exactly the no-overflow
  facts of the negative branch.›
lemma ms_wrap_int'_Some: "ms_wrap_int' x s = Some (sint x)"
proof -
  have n: "sint x < 0" if "¬ x ≤ 0x7FFFFFFF"
  proof -
    have "0x80000000 ≤ x" using that by (simp add: not_le word_less_nat_alt word_le_nat_alt)
    then have "msb x" using msb_big[of x] by simp
    then show ?thesis by (simp add: word_msb_sint)
  qed
  have l: "- (2 ^ 31) ≤ sint x" using sint_ge[of x] by simp
  show ?thesis
  proof (cases "x ≤ 0x7FFFFFFF")
    case True
    then show ?thesis unfolding ms_wrap_int'_def by (simp add: ocondition_def oreturn_def K_def)
  next
    case False
    then have "sint x < 0" by (rule n)
    then show ?thesis unfolding ms_wrap_int'_def using False l
      by (simp add: ocondition_def oguard_def obind_def oreturn_def K_def INT_MAX_def)
  qed
qed

section ‹The watch-list loops of ‹reloc_all››

definition wupd :: "nat ⇒ (watcher list ⇒ watcher list) ⇒ cst ⇒ cst" where
  "wupd i g c = c⦇cst.wl := (cst.wl c)[i := (g (fst (cst.wl c ! i)), snd (cst.wl c ! i))]⦈"

lemma wupd_sel[simp]: "ar (wupd i g c) = ar c" "wupd i g (c⦇ar := A⦈) = (wupd i g c)⦇ar := A⦈"
  "length (cst.wl (wupd i g c)) = length (cst.wl c)"
  "i < length (cst.wl c) ⟹ cst.wl (wupd i g c) ! i = (g (fst (cst.wl c ! i)), snd (cst.wl c ! i))"
  by (simp_all add: wupd_def)

lemma wupd_wupd[simp]: "i < length (cst.wl c) ⟹ wupd i g (wupd i h c) = wupd i (g ∘ h) c"
  by (simp add: wupd_def)

lemma wupd_id: "wupd i id c = c"
  by (cases "i < length (cst.wl c)") (simp_all add: wupd_def)

lemma wlist_step:
  assumes "j < length W" "∀x∈wref ` set (take j W). ρ'' x = ρ' x"
  shows "(map (apfst ρ') (take j W) @ drop j W)[j := (ρ'' (wref (W ! j)), wblk (W ! j))] =
         map (apfst ρ'') (take (Suc j) W) @ drop (Suc j) W"
proof -
  have "map (apfst ρ') (take j W) = map (apfst ρ'') (take j W)" using assms(2) by (auto simp: apfst_def map_prod_def split_beta)
  then show ?thesis using assms(1)
    by (simp add: list_update_append take_Suc_conv_app_nth Cons_nth_drop_Suc[symmetric] apfst_def map_prod_def split_beta)
qed

lemma ent_disj:
  assumes rep: "solver_rep s p c" and i: "i < length (cst.wl c)"
  shows "ptr_span (ent s (swl p) i) ⊆ sfp s p" "ptr_span (ent s (swl p) i) ∩ alloc.blk s (sar p) = {}"
proof -
  have r: "wl_rep s (swl p) (cst.wl c)" by (rule solver_rep_wl[OF rep])
  have "ptr_span (ent s (swl p) i) ⊆ watcher.fp s (ent s (swl p) i)" by (simp add: watcher.fp_def)
  also have "… ⊆ cfp s p CWl" using wl_ent_fp[OF r i] by simp
  finally have e: "ptr_span (ent s (swl p) i) ⊆ cfp s p CWl" .
  show "ptr_span (ent s (swl p) i) ⊆ sfp s p" using e cfp_sfp[of s p CWl] by blast
  show "ptr_span (ent s (swl p) i) ∩ alloc.blk s (sar p) = {}" using e alloc_blk_disj(2)[OF rep, of CWl] by auto
qed

lemma swl_disj:
  assumes rep: "solver_rep s p c"
  shows "ptr_span (swl p) ⊆ sfp s p" "ptr_span (swl p) ∩ alloc.blk s (sar p) = {}"
proof -
  have "ptr_span (swl p) ⊆ ptr_span p" using fspan_sub[of p CWl] by simp
  then show "ptr_span (swl p) ⊆ sfp s p" "ptr_span (swl p) ∩ alloc.blk s (sar p) = {}"
    using span_sfp[of p s] alloc_blk_disj(1)[OF rep] by blast+
qed

lemma wl_inner_spec:
  assumes G: "gst p tgt S0 R ρ T c u0" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and i: "unat i < length (cst.wl c)" and L: "wref ` set (fst (cst.wl c ! unat i)) ⊆ arefs S0"
    and ls: "lsts = wdata u0 (swl p)"
    and wa: "watchers = MsWatcherVec_C.data_C (heap_MsWatcherVec_C u0 (ent u0 (swl p) (unat i)))"
  shows "wl_inner p tgt lsts i watchers ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀j. r = Result j ⟶ (∃R' ρ' T'. gst p tgt S0 R' ρ' T'
          ((wupd (unat i) (map (apfst ρ')) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ wref ` set (fst (cst.wl c ! unat i)) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        wdata u (swl p) = lsts))⦄"
proof -
  let ?W = "fst (cst.wl c ! unat i)" and ?own = "ptr_val tgt" and ?i = "unat i"
  let ?ci = "λρ' R' j. (wupd ?i (λW. map (apfst ρ') (take j W) @ drop j W) c)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(j::64 word) u. ∃R' ρ' T'. gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u ∧ unat j ≤ length ?W ∧
     R' = R ∪ wref ` set (take (unat j) ?W) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     wdata u (swl p) = lsts ∧ MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) ?i)) = watchers"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gst_def wupd_id[unfolded id_def])
    then show ?thesis unfolding I_def using G ls wa by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding wl_inner_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀j. r = Result j ⟶ I j u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(j::64 word, u). length ?W - unat j)"])
    subgoal premises P for j u
    proof -
      obtain R' ρ' T' where ij: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u" "unat j ≤ length ?W"
          "R' = R ∪ wref ` set (take (unat j) ?W)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "wdata u (swl p) = lsts" "MsWatcherVec_C.data_C (heap_MsWatcherVec_C u (ent u (swl p) ?i)) = watchers"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat j)"
      have rep: "solver_rep u p ?c" using ij(1) by (simp add: gst_def)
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
      have dt: "arena_fp u tgt ∩ sfp u p = {}" using ij(1) by (simp add: gst_def)
      note ED = ent_disj[OF rep li] and SD = swl_disj[OF rep]
      note C = gc_reloc_wl[OF ij(1) wf0 nr0 li lt' v', unfolded kj uint_nat[of j, symmetric]]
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
          consider (z) "r = Result 0" "gst p tgt S0 R' ρ' T' ?c t"
            | (o) ρ'' T'' where "r = Result 1" "gst p tgt S0 (insert (wref (?W ! unat j)) R') ρ'' T''
                 ((?c⦇cst.wl := (cst.wl ?c)[?i := ((fst (cst.wl ?c ! ?i))[unat j := (ρ'' (wref (?W ! unat j)), wblk (?W ! unat j))],
                                                    snd (cst.wl ?c ! ?i))]⦈)⦇ar := gc_mark S0 (insert (wref (?W ! unat j)) R') ρ'' ?own⦈) t"
                 "∀x∈R'. ρ'' x = ρ' x"
            using Q by blast
          then show ?thesis
          proof cases
            case z
            show ?thesis using z(1)
              supply gc_fail_vcg[OF z(2) gs0, runs_to_vcg]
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
                using o(2)[unfolded eq] by (simp add: gst_def)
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
      obtain R' ρ' T' where ij: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat j)) u" "unat j ≤ length ?W"
          "R' = R ∪ wref ` set (take (unat j) ?W)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "wdata u (swl p) = lsts"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat j))" using ij(1) by (simp add: gst_def)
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

definition wrs :: "(watcher list × bool) list ⇒ 32 word set" where
  "wrs WL = (⋃x∈set WL. wref ` set (fst x))"

lemma wrs_simps[simp]: "wrs [] = {}" "wrs (x # xs) = wref ` set (fst x) ∪ wrs xs" "wrs (xs @ ys) = wrs xs ∪ wrs ys"
  by (auto simp: wrs_def)

lemma wl_list_step:
  assumes "i < length WL" "∀x∈wrs (take i WL). ρ'' x = ρ' x"
  shows "(reloc_wl ρ' (take i WL) @ drop i WL)[i := (map (apfst ρ'') (fst (WL ! i)), snd (WL ! i))] =
         reloc_wl ρ'' (take (Suc i) WL) @ drop (Suc i) WL"
proof -
  have "reloc_wl ρ' (take i WL) = reloc_wl ρ'' (take i WL)"
    using assms(2) unfolding reloc_wl_def wrs_def
    by (auto simp: apfst_def map_prod_def split_beta intro!: map_cong)
  then show ?thesis using assms(1)
    by (simp add: list_update_append take_Suc_conv_app_nth Cons_nth_drop_Suc[symmetric] reloc_wl_def
                  apfst_def map_prod_def split_beta)
qed

lemma wl_loop_spec:
  assumes G: "gst p tgt S0 R ρ T c u0" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and L: "wrs (cst.wl c) ⊆ arefs S0" and ls: "lsts = wdata u0 (swl p)"
  shows "wl_loop p tgt lsts ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gst p tgt S0 R' ρ' T'
          ((c⦇cst.wl := reloc_wl ρ' (cst.wl c)⦈)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ wrs (cst.wl c) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u))⦄"
proof -
  let ?WL = "cst.wl c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' i. (c⦇cst.wl := reloc_wl ρ' (take i ?WL) @ drop i ?WL⦈)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?WL ∧
     R' = R ∪ wrs (take (unat i) ?WL) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧ wdata u (swl p) = lsts"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gst_def reloc_wl_def)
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
      obtain R' ρ' T' where ii: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?WL"
          "R' = R ∪ wrs (take (unat i) ?WL)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u" "wdata u (swl p) = lsts"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using ii(1) by (simp add: gst_def)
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
      note C = wl_inner_spec[OF ii(1) wf0 nr0 li L' ii(6)[symmetric] we]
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
          obtain R'' ρ'' T'' where o: "gst p tgt S0 R'' ρ'' T''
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
          moreover have "IS_VALID(MsSolver_C) t p" using o(1) by (auto simp: gst_def intro: solver_rep_valid)
          ultimately show ?thesis using M
            by runs_to_vcg
        qed
        done
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?WL"
          "R' = R ∪ wrs (take (unat i) ?WL)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using ii(1) by (simp add: gst_def)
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

section ‹‹ms_solver_locked› with an exact frame›

text ‹‹ms_solver_locked'_spec› (BCP3) states an ‹sstep› frame, which allows
  changes inside the solver footprint.  ‹reloc_all› caches ‹reasons.data›
  across the call, so it needs that the call only touches its out cell and a
  stack cell; this is the success path (‹lk_ok›) with that frame.›
lemma lk_tail_frame:
  fixes first :: MsLit_C and r :: "32 word"
  assumes rep: "solver_rep s p cs" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)"
    and nn: "¬ failed cs" "0 ≤ lit_of first" "lit_var (lit_of first) < nv cs"
  defines "lval ≡ lbool_eq (lit_value (ass cs) (lit_of first)) 0 ∧ rsn cs ! lit_var (lit_of first) ≠ cref_undef ∧
                 rsn cs ! lit_var (lit_of first) = r"
  shows "lk_tail p r out first ∙ s ⦃λres t. res = Result 1 ∧ heap_w8 t out = (if lval then 1 else 0) ∧
     (∃B. B ⊆ stack_free (heap_typing s) ∧ lframe (B ∪ ptr_span out) s t) ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x)⦄"
proof -
  define vv where "vv = (if lval then 1 else 0 :: 8 word)"
  have dout: "ptr_span out ∩ sfp s p = {}" and nsf: "∀x∈ptr_span out. x ∉ stack_free (heap_typing s)"
    using lo by (auto simp: sloc_def)
  show ?thesis
    unfolding lk_tail_def vv_def[symmetric]
    apply (rule MsLbool_C.runs_to_with_fresh_stack_ptr(1))
    subgoal premises A for d ptr vs
    proof -
      note sfa = stack_alloc_facts[OF A(1)]
      let ?s1 = "heap_MsLbool_C.stack_ptr_acquire 1 vs ptr d s"
      have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
        using lbool_stack_acquire[OF A(1), of vs] by simp_all
      have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
      have r1: "solver_rep ?s1 p cs" using solver_rep_frame[OF rep fr1 dj0] by simp
      have v1: "IS_VALID(MsLbool_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
      have dop: "ptr_span out ∩ ptr_span ptr = {}" using sfa(2) nsf by blast
      have vo1: "IS_VALID(8 word) ?s1 out" using lframe_valid[OF fr1] dop vo by blast
      note val' = ms_solver_value'_spec[OF r1, of first ptr]
      let ?v0 = "lit_value (ass cs) (lit_of first)"
      define s2 where "s2 = heap_MsLbool_C_update (λh. h(ptr := MsLbool_C ?v0)) ?s1"
      have vs: "ms_solver_value' p first ptr ∙ ?s1 ⦃λr t. r = Result 1 ∧ t = s2⦄"
        by (rule runs_to_weaken[OF val']) (use nn v1 in ‹auto simp: s2_def›)
      have f12: "lframe (ptr_span ptr) ?s1 s2"
        unfolding s2_def lframe_def heaps_agree_def using ptr_span_disj_neq[of _ ptr] by auto
      have r2: "solver_rep s2 p cs" using solver_rep_frame[OF r1 f12] dj0 solver_rep_frame[OF rep fr1 dj0] by simp
      have lv: "ms_lit_var' first s' = Some (int (lit_var (lit_of first)))" for s' by (rule ms_lit_var'_spec[OF nn(2)])
      note RS = rsn_read[OF r2, of "lit_var (lit_of first)"]
      have rv: "lit_var (lit_of first) < length (rsn cs)" using nn(3) lr by simp
      define s3 where "s3 = heap_w8_update (λh. h(out := vv)) s2"
      have f23: "lframe (ptr_span out) s2 s3" unfolding s3_def by (rule lframe_heap_w8_upd0) simp
      have ty3: "heap_typing s3 = d" using ty1 by (simp add: s3_def s2_def)
      have tyt: "∀x∈ptr_span ptr. heap_typing s3 x = d x" using ty3 by simp
      let ?t3 = "heap_MsLbool_C.stack_ptr_release 1 ptr s3"
      have lr3: "lframe (ptr_span ptr) s3 ?t3" by (rule lbool_stack_release_local[OF A(1) tyt])
      have L: "lframe (ptr_span ptr ∪ ptr_span out) s ?t3"
        using lframe_trans[OF lframe_trans[OF lframe_trans[OF fr1 f12] f23] lr3] by (rule lframe_mono) blast
      have hw: "heap_w8 ?t3 out = vv"
      proof -
        have "heap_w8 ?t3 out = heap_w8 s3 out"
          using lr3 dop by (simp add: lframe_def heaps_agree_def Int_commute)
        then show ?thesis by (simp add: s3_def)
      qed
      have tyo: "∀x∈ptr_span out. heap_typing ?t3 x = heap_typing s x"
      proof
        fix x assume x: "x ∈ ptr_span out"
        have "x ∉ ptr_span ptr" using x dop by blast
        then have "heap_typing ?t3 x = heap_typing s3 x" "heap_typing ?s1 x = heap_typing s x"
          using lframe_typing_out[OF lr3] lframe_typing_out[OF fr1] by simp_all
        moreover have "heap_typing s3 = heap_typing ?s1" by (simp add: s3_def s2_def)
        ultimately show "heap_typing ?t3 x = heap_typing s x" by simp
      qed
      have post: "1 = (1::8 word) ∧ heap_w8 ?t3 out = vv ∧
                  (∃B. B ⊆ stack_free (heap_typing s) ∧ lframe (B ∪ ptr_span out) s ?t3) ∧
                  (∀x∈ptr_span out. heap_typing ?t3 x = heap_typing s x)"
        using hw L sfa(2) tyo by blast
      have eqv: "ms_lbool_equal' (MsLbool_C ?v0) (MsLbool_C 0) = (if lbool_eq ?v0 0 then 1 else 0)"
        by (simp add: ms_lbool_equal'_spec)
      have vve: "(if (if lbool_eq ?v0 0 then 1 else 0 :: 8 word) ≠ 0 ∧ rsn cs ! lit_var (lit_of first) ≠ 0xFFFFFFFF ∧
                    rsn cs ! lit_var (lit_of first) = r then 1 else 0) = vv"
        by (simp add: vv_def lval_def cref_undef_def)
      show ?thesis
        supply runs_to_weaken[OF vs, runs_to_vcg] runs_to_weaken[OF vs[unfolded One_nat_def], runs_to_vcg]
        apply runs_to_vcg
        apply (simp_all add: lv split del: if_split)
        apply runs_to_vcg
        using RS[OF rv] vo1 eqv vve post
        by (simp_all add: s2_def s3_def)
    qed
    done
qed

lemma ms_solver_locked'_frame:
  assumes rep: "solver_rep s p cs" and wf: "arena_wf (ar cs)" and lr: "length (rsn cs) = nv cs"
    and vo: "IS_VALID(8 word) s out" and lo: "sloc s p (ptr_span out)" and ok: "lk_ok cs r"
  shows "ms_solver_locked' p r out ∙ s ⦃λres t. res = Result 1 ∧ heap_w8 t out = (if lk_val cs r then 1 else 0) ∧
     (∃B. B ⊆ stack_free (heap_typing s) ∧ lframe (B ∪ ptr_span out) s t) ∧
     (∀x∈ptr_span out. heap_typing t x = heap_typing s x)⦄"
proof -
  note G = clause_get(1)[OF rep wf, of r]
  have fr: "(failed_C (heap_MsSolver_C s p) ≠ 0) = failed cs" by (rule bcp_failed_read[OF rep])
  have vs: "IS_VALID(MsSolver_C) s p" by (rule solver_rep_valid[OF rep])
  have nf: "¬ failed cs" and rin: "r ∈ arefs (ar cs)" and ne: "clits cs r ≠ []" and l00: "0 ≤ clits cs r ! 0"
    and l0v: "lit_var (clits cs r ! 0) < nv cs"
    using ok by (simp_all add: lk_ok_def)
  note C = clause_ptr[OF rep wf rin] and CC = clause_cells[OF clause_ptr(1)[OF rep wf rin]]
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

section ‹Frames with a local stack cell›

lemma gstep_typing_keep:
  assumes st: "gstep p tgt s X t" and x: "x ∉ sfp s p ∪ arena_fp s tgt ∪ X"
    and ty: "fst (heap_typing s x)" and ns: "x ∉ stack_free (heap_typing s)"
  shows "heap_typing t x = heap_typing s x" "x ∉ sfp t p ∪ arena_fp t tgt"
proof -
  obtain B where b: "sfresh s (sfp s p ∪ arena_fp s tgt) B" "lframe (sfp s p ∪ arena_fp s tgt ∪ B ∪ X) s t"
      "sfp t p ∪ arena_fp t tgt ⊆ sfp s p ∪ arena_fp s tgt ∪ B"
    using st by (auto simp: gstep_def)
  have "x ∉ B" using b(1) x ty ns by (auto simp: sfresh_def)
  then show "heap_typing t x = heap_typing s x" "x ∉ sfp t p ∪ arena_fp t tgt"
    using lframe_typing_out[OF b(2)] x b(3) by blast+
qed

lemma gstep_span_keep:
  assumes st: "gstep p tgt s X t" and d: "A ∩ (sfp s p ∪ arena_fp s tgt ∪ X) = {}"
    and ty: "∀x∈A. fst (heap_typing s x)" and ns: "A ∩ stack_free (heap_typing s) = {}"
  shows "∀x∈A. heap_typing t x = heap_typing s x" "A ∩ (sfp t p ∪ arena_fp t tgt) = {}"
    "A ∩ stack_free (heap_typing t) = {}"
proof -
  show T: "∀x∈A. heap_typing t x = heap_typing s x" using gstep_typing_keep(1)[OF st] d ty ns by blast
  show "A ∩ (sfp t p ∪ arena_fp t tgt) = {}" using gstep_typing_keep(2)[OF st] d ty ns by blast
  show "A ∩ stack_free (heap_typing t) = {}"
  proof (rule ccontr)
    assume "A ∩ stack_free (heap_typing t) ≠ {}"
    then obtain x where x: "x ∈ A" "x ∈ stack_free (heap_typing t)" by blast
    have "x ∈ stack_free (heap_typing s)" using stack_free_pt[OF x(2), of "heap_typing s"] T x(1) by simp
    then show False using x(1) ns by blast
  qed
qed

lemma gstep_trans_loc:
  assumes 1: "gstep p a s X t" and ty: "∀x∈X. heap_typing t x = heap_typing s x" and 2: "gstep p a t Y u"
  shows "gstep p a s (X ∪ Y) u"
proof -
  let ?F = "λs. sfp s p ∪ arena_fp s a"
  obtain B1 where b1: "sfresh s (?F s) B1" "lframe (?F s ∪ B1 ∪ X) s t" "?F t ⊆ ?F s ∪ B1"
    using 1 by (auto simp: gstep_def)
  obtain B2 where b2: "sfresh t (?F t) B2" "lframe (?F t ∪ B2 ∪ Y) t u" "?F u ⊆ ?F t ∪ B2"
    using 2 by (auto simp: gstep_def)
  have fr: "lframe (?F s ∪ (B1 ∪ B2) ∪ (X ∪ Y)) s u"
    by (rule lframe_mono[OF lframe_trans[OF b1(2) b2(2)]]) (use b1(3) in blast)
  have sf: "sfresh s (?F s) (B1 ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B2"
    show "x ∈ ?F s ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ?F s ∪ B1")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" using x by blast
      have tyx: "heap_typing t x = heap_typing s x"
        using False lframe_typing_out[OF b1(2)] ty by (cases "x ∈ X") auto
      have "x ∉ ?F t" using False b1(3) by blast
      then have "¬ fst (heap_typing t x) ∨ x ∈ stack_free (heap_typing t)" using b2(1) xB2 by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "¬ fst (heap_typing t x)" then show ?thesis using tyx by simp
      next
        assume "x ∈ stack_free (heap_typing t)"
        then show ?thesis using stack_free_pt[of x "heap_typing t" "heap_typing s"] tyx by simp
      qed
    qed
  qed
  have tk: "tkeep a s u" using 1 2 tkeep_trans by (auto simp: gstep_def)
  show ?thesis unfolding gstep_def using fr sf b2(3) b1(3) tk by blast
qed

lemma w8_stack_wrapG:
  assumes rep: "solver_rep s p cs" and rt: "arena_rep s tgt T"
    and al: "(ptr, d) ∈ stack_allocs 1 S TYPE(8 word) (heap_typing s)"
    and body: "⋀s1. solver_rep s1 p cs ⟹ sfp s1 p = sfp s p ⟹ arena_rep s1 tgt T ⟹ arena_fp s1 tgt = arena_fp s tgt ⟹
                IS_VALID(8 word) s1 ptr ⟹ sloc s1 p (ptr_span ptr) ⟹ ptr_span ptr ∩ arena_fp s1 tgt = {} ⟹
                lframe (ptr_span ptr) s s1 ⟹ heap_typing s1 = d ⟹
        f ∙ s1 ⦃λr t. gstep p tgt s1 (ptr_span ptr) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing s1 x) ∧
                     (∃cs'. solver_rep t p cs') ∧ (∃T'. arena_rep t tgt T') ∧ R r t⦄"
    and Rst: "⋀r t. R r t ⟹ ptr_span ptr ∩ (sfp t p ∪ arena_fp t tgt) = {} ⟹
                     lframe (ptr_span ptr) t (heap_w8.stack_ptr_release 1 ptr t) ⟹ R r (heap_w8.stack_ptr_release 1 ptr t)"
  shows "f ∙ (heap_w8.stack_ptr_acquire 1 vs ptr d s) ⦃λr t. (∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧
           gstep p tgt s {} (heap_w8.stack_ptr_release 1 ptr t) ∧ R r (heap_w8.stack_ptr_release 1 ptr t)⦄"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs ptr d s"
  let ?F = "λs. sfp s p ∪ arena_fp s tgt"
  note sfa = stack_alloc_facts[OF al]
  have fr1: "lframe (ptr_span ptr) s ?s1" and ty1: "heap_typing ?s1 = d"
    using w8_stack_acquire[OF al, of vs] by simp_all
  have dj0: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
  have da0: "ptr_span ptr ∩ arena_fp s tgt = {}" using arena_rep_stack_disj[OF rt] sfa(2) by blast
  have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep fr1 dj0])
  have a1: "arena_rep ?s1 tgt T ∧ arena_fp ?s1 tgt = arena_fp s tgt" by (rule arena_rep_frame[OF rt fr1 da0])
  have v1: "IS_VALID(8 word) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] ty1 by simp
  have nsf: "ptr_span ptr ∩ stack_free d = {}" by (rule root_valid_not_stack_free[OF sfa(3)]) simp
  have tyd: "∀x∈ptr_span ptr. fst (d x)" using root_ptr_valid_typed[OF sfa(3)] by blast
  have sf0: "sfresh s (?F s) (ptr_span ptr)" using sfa(2) by (auto simp: sfresh_def)
  have xl1: "sloc ?s1 p (ptr_span ptr)" unfolding sloc_def ty1 using tyd nsf dj0 r1 by (auto simp: disjoint_iff)
  have da1: "ptr_span ptr ∩ arena_fp ?s1 tgt = {}" using da0 a1 by simp
  show ?thesis
  proof (rule runs_to_weaken[OF body[OF r1[THEN conjunct1] r1[THEN conjunct2] a1[THEN conjunct1] a1[THEN conjunct2] v1 xl1 da1 fr1 ty1]])
    fix r t
    assume P: "gstep p tgt ?s1 (ptr_span ptr) t ∧ (∀x∈ptr_span ptr. heap_typing t x = heap_typing ?s1 x) ∧
               (∃cs'. solver_rep t p cs') ∧ (∃T'. arena_rep t tgt T') ∧ R r t"
    obtain B where b: "sfresh ?s1 (?F ?s1) B" "lframe (?F ?s1 ∪ B ∪ ptr_span ptr) ?s1 t" "?F t ⊆ ?F ?s1 ∪ B"
      using P by (auto simp: gstep_def)
    obtain cs' where rt': "solver_rep t p cs'" using P by blast
    obtain T' where at': "arena_rep t tgt T'" using P by blast
    have F1: "?F ?s1 = ?F s" using r1 a1 by simp
    have Bdj: "B ∩ ptr_span ptr = {}"
    proof (rule ccontr)
      assume "B ∩ ptr_span ptr ≠ {}"
      then obtain x where x: "x ∈ B" "x ∈ ptr_span ptr" by blast
      have "x ∈ ?F ?s1 ∨ ¬ fst (heap_typing ?s1 x) ∨ x ∈ stack_free (heap_typing ?s1)"
        using b(1) x(1) by (simp add: sfresh_def)
      then show False using x(2) dj0 da0 F1 tyd nsf ty1 by auto
    qed
    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x" using P ty1 by simp
    let ?t3 = "heap_w8.stack_ptr_release 1 ptr t"
    have lr: "lframe (ptr_span ptr) t ?t3" by (rule w8_stack_release_local[OF al tyt])
    have djt: "ptr_span ptr ∩ ?F t = {}" using b(3) Bdj dj0 da0 F1 by blast
    have sfB: "sfresh s (?F s) (ptr_span ptr ∪ B)"
      by (rule sfresh_back[OF fr1 _ sf0]) (use b(1) F1 in simp)
    have r3: "sfp ?t3 p = sfp t p" using solver_rep_frame[OF rt' lr] djt by blast
    have a3: "arena_fp ?t3 tgt = arena_fp t tgt" using arena_rep_frame[OF at' lr] djt by blast
    have L: "lframe (?F s ∪ (ptr_span ptr ∪ B) ∪ {}) s ?t3"
    proof -
      have "lframe (ptr_span ptr ∪ (?F ?s1 ∪ B ∪ ptr_span ptr) ∪ ptr_span ptr) s ?t3"
        by (rule lframe_trans[OF lframe_trans[OF fr1 b(2)] lr])
      then show ?thesis by (rule lframe_mono) (use F1 in auto)
    qed
    have dpt: "ptr_span tgt ∩ ptr_span ptr = {}" using da0 arena_span_sub[of tgt s] by blast
    have tk1: "tkeep tgt ?s1 t" using P by (simp add: gstep_def)
    have tk3: "tkeep tgt s ?t3"
      by (rule tkeep_trans[OF tkeep_trans[OF lframe_tkeep[OF fr1] tk1] lframe_tkeep[OF lr]]) (use dpt in blast)+
    have "gstep p tgt s {} ?t3" unfolding gstep_def
      by (intro conjI exI[of _ "ptr_span ptr ∪ B"]) (use L sfB r3 a3 b(3) F1 tk3 in auto)
    moreover have "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
    ultimately show "(∀i<1. root_ptr_valid (heap_typing t) (ptr +⇩p int i)) ∧ gstep p tgt s {} ?t3 ∧ R r ?t3"
      using Rst[OF _ djt lr] P by simp
  qed
qed

section ‹The trail loop of ‹reloc_all››

lemma gst_frame:
  assumes G: "gst p tgt S0 R ρ T c t" and fr: "lframe X t u" and d: "X ∩ (sfp t p ∪ arena_fp t tgt) = {}"
  shows "gst p tgt S0 R ρ T c u ∧ sfp u p = sfp t p ∧ arena_fp u tgt = arena_fp t tgt"
proof -
  have g: "solver_rep t p c" "arena_rep t tgt T" using G by (simp_all add: gst_def)
  have s: "solver_rep u p c ∧ sfp u p = sfp t p" by (rule solver_rep_frame[OF g(1) fr]) (use d in blast)
  have a: "arena_rep u tgt T ∧ arena_fp u tgt = arena_fp t tgt" by (rule arena_rep_frame[OF g(2) fr]) (use d in blast)
  show ?thesis using G s a by (simp add: gst_def)
qed

definition trR where
  "trR p tgt S0 R ρ c v reason reasons r t ≡
     (r = Exn (0::8 word) ∧ Dead t p ∧ (∃T. arena_rep t tgt T) ∧ arena_fp t tgt ∩ sfp t p = {}) ∨
     (r = Result () ∧ (∃ρ' T'. gst p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) t ∧
        (∀x∈R. ρ' x = ρ x) ∧ MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons))"

definition gloc :: "MsSolver_C ptr ⇒ MsArena_C ptr ⇒ lifted_globals ⇒ addr set ⇒ lifted_globals ⇒ bool" where
  "gloc p tgt s1 X a ≡ gstep p tgt s1 X a ∧ (∀x∈X. heap_typing a x = heap_typing s1 x) ∧
     X ∩ (sfp a p ∪ arena_fp a tgt) = {} ∧ (∀x∈X. fst (heap_typing a x)) ∧ X ∩ stack_free (heap_typing a) = {}"

lemma gloc_step:
  assumes L: "gloc p tgt s1 X a" and st: "gstep p tgt a {} b"
  shows "gloc p tgt s1 X b"
proof -
  have l: "gstep p tgt s1 X a" "∀x∈X. heap_typing a x = heap_typing s1 x" "X ∩ (sfp a p ∪ arena_fp a tgt) = {}"
    "∀x∈X. fst (heap_typing a x)" "X ∩ stack_free (heap_typing a) = {}"
    using L unfolding gloc_def by blast+
  note K = gstep_span_keep[OF st _ l(4) l(5)]
  have k: "∀x∈X. heap_typing b x = heap_typing a x" "X ∩ (sfp b p ∪ arena_fp b tgt) = {}"
    "X ∩ stack_free (heap_typing b) = {}" using K l(3) by auto
  have "gstep p tgt s1 (X ∪ {}) b" by (rule gstep_trans_loc[OF l(1) l(2) st])
  then show ?thesis unfolding gloc_def using k l by auto
qed

lemma gloc_fail:
  assumes L: "gloc p tgt s1 X t" and G: "gst p tgt S0 R ρ T c t"
  shows "solver_fail' p ∙ t ⦃λr u. r = Result 0 ∧ gloc p tgt s1 X u ∧ Dead u p ∧ (∃T. arena_rep u tgt T) ∧
                                  arena_fp u tgt ∩ sfp u p = {}⦄"
  by (rule runs_to_weaken[OF gc_fail[OF G gstep_refl]]) (use gloc_step[OF L] in ‹auto simp: gdead_def›)

lemma tr_reloc_branch:
  assumes Gw: "gst p tgt S0 R ρ T c w" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "v < length (rsn c)" and rin: "rsn c ! v ∈ arefs S0"
    and dw: "MsCRefVec_C.data_C (heap_MsCRefVec_C w (cvp p CReasons)) = reasons" and var: "uint var = int v"
    and L: "gloc p tgt s1 X w"
    and Qh: "⋀r t. gloc p tgt s1 X t ⟹ (∃cs'. solver_rep t p cs') ⟹ (∃T'. arena_rep t tgt T') ⟹
                  trR p tgt S0 R ρ c v (rsn c ! v) reasons r t ⟹ Q r t"
  shows "ms_arena_reloc' (sar p) (reasons +⇩p uint var) tgt ∙ w
     ⦃λRes b t. when (b = 0) (liftE (solver_fail' p) >>= throw) ∙ t ⦃Q⦄⦄"
proof -
  have k: "v < length (cget CReasons c)" using v by simp
  have vin: "cget CReasons c ! v ∈ arefs S0" using rin by simp
  have rep: "solver_rep w p c" and dt: "arena_fp w tgt ∩ sfp w p = {}" using Gw by (simp_all add: gst_def)
  have qs: "ptr_span (cvp p CReasons) ⊆ sfp w p" "ptr_span (cvp p CReasons) ∩ alloc.blk w (sar p) = {}"
    using cvp_struct[of p CReasons] span_sfp[of p w] alloc_blk_disj(1)[OF rep] by blast+
  note C = gc_reloc_cvec[OF Gw wf0 nr0 k vin, unfolded dw var[symmetric]]
  show ?thesis
    apply (rule runs_to_weaken[OF C])
    subgoal premises Q for r t
    proof -
      have gs: "gstep p tgt w {} t" and kp: "rkeep p tgt (reasons +⇩p uint var) w t" using Q by blast+
      have L1: "gloc p tgt s1 X t" by (rule gloc_step[OF L gs])
      have dk: "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
        using rkeep_heaps(1)[OF kp rep dt qs] dw by simp
      consider (z) "r = Result 0" "gst p tgt S0 R ρ T c t"
        | (o) ρ'' T'' where "r = Result 1" "gst p tgt S0 (insert (rsn c ! v) R) ρ'' T''
             ((cupd CReasons (λxs. xs[v := ρ'' (rsn c ! v)]) c)⦇ar := gc_mark S0 (insert (rsn c ! v) R) ρ'' (ptr_val tgt)⦈) t"
             "∀x∈R. ρ'' x = ρ x"
        using Q by auto
      then show ?thesis
      proof cases
        case z
        show ?thesis using z(1)
          supply runs_to_weaken[OF gloc_fail[OF L1 z(2)], runs_to_vcg]
          apply simp
          apply runs_to_vcg
          by (rule Qh) (auto simp: trR_def Dead_def)
      next
        case o
        have "trR p tgt S0 R ρ c v (rsn c ! v) reasons (Result ()) t"
          unfolding trR_def using o(2,3) dk by blast
        moreover have "∃cs'. solver_rep t p cs'" "∃T'. arena_rep t tgt T'" using o(2) by (auto simp: gst_def)
        ultimately show ?thesis using o(1) L1 Qh by simp
      qed
    qed
    done
qed

lemma trR_frame:
  assumes R: "trR p tgt S0 R ρ c v reason reasons r t" and d: "X ∩ (sfp t p ∪ arena_fp t tgt) = {}"
    and fr: "lframe X t u"
  shows "trR p tgt S0 R ρ c v reason reasons r u"
proof -
  have dS: "ptr_span (cvp p CReasons) ∩ X = {}" using d cvp_struct[of p CReasons] span_sfp[of p t] by blast
  show ?thesis
  proof (cases "r = Result ()")
    case True
    then obtain ρ' T' where o: "gst p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) t"
        "∀x∈R. ρ' x = ρ x" "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
      using R by (auto simp: trR_def)
    have "gst p tgt S0 (insert reason R) ρ' T'
          ((cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 (insert reason R) ρ' (ptr_val tgt)⦈) u"
      using gst_frame[OF o(1) fr d] by blast
    moreover have "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
      using heap_MsCRefVec_C_lframe'[OF fr dS] o(3) by simp
    ultimately show ?thesis using True o(2) by (auto simp: trR_def)
  next
    case False
    then have o: "r = Exn 0" "Dead t p" "∃T. arena_rep t tgt T" "arena_fp t tgt ∩ sfp t p = {}"
      using R by (auto simp: trR_def)
    obtain cs where cs: "solver_rep t p cs" using o(2) by (auto simp: Dead_def)
    obtain T where T: "arena_rep t tgt T" using o(3) by blast
    have "Dead u p" by (rule Dead_frame[OF o(2) fr]) (use d in blast)
    moreover have "sfp u p = sfp t p" using solver_rep_frame[OF cs fr] d by blast
    moreover have "arena_rep u tgt T ∧ arena_fp u tgt = arena_fp t tgt" using arena_rep_frame[OF T fr] d by blast
    ultimately show ?thesis using o by (auto simp: trR_def)
  qed
qed

lemma tr_reason_spec:
  assumes G: "gst p tgt S0 R ρ T c u0" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and v: "v < length (rsn c)" and lr: "length (rsn c) = nv c"
    and rs: "reasons = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p CReasons))"
    and var: "uint var = int v" and rn: "reason = rsn c ! v"
    and ok: "reason ≠ cref_undef ⟹ reason ∈ arefs S0 ∧ (reason ∉ R ⟶ lk_ok c reason ∧ lk_val c reason)"
  shows "tr_reason p tgt reasons var reason ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀x. r = Result x ⟶ (∃R' ρ' T'. gst p tgt S0 R' ρ' T'
          ((if reason = cref_undef then c else cupd CReasons (λxs. xs[v := ρ' reason]) c)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = (if reason = cref_undef then R else insert reason R) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons))⦄"
proof (cases "reason = cref_undef")
  case True
  have "c⦇ar := gc_mark S0 R ρ (ptr_val tgt)⦈ = c" using G by (simp add: gst_def)
  then show ?thesis unfolding tr_reason_def using True G rs
    apply (simp add: cref_undef_def)
    apply runs_to_vcg
    by (intro exI[of _ ρ]) auto
next
  case False
  have g: "solver_rep u0 p c" "ar c = gc_mark S0 R ρ (ptr_val tgt)" "arena_rep u0 tgt T" "relinv S0 R ρ T"
    "arena_fp u0 tgt ∩ sfp u0 p = {}"
    using G by (simp_all add: gst_def)
  have wfc: "arena_wf (ar c)" using g(2) wf0 by simp
  have rin: "reason ∈ arefs S0" and lk: "reason ∉ R ⟹ lk_ok c reason ∧ lk_val c reason" using ok False by auto
  have rin': "reason ∈ arefs (ar c)" using rin g(2) by simp
  have gc: "ms_arena_get_const' (sar p) reason u0 = Some (cpt u0 (sar p) (ar c) reason)"
    using clause_get(1)[OF g(1) wfc, of reason] rin' by simp
  have nn: "cpt u0 (sar p) (ar c) reason ≠ NULL" by (rule solver_cpt_nn[OF g(1) wfc rin'])
  have rlc: "s_reloced (a_slots (ar c) ! aidx (ar c) reason) ⟷ reason ∈ R"
    using gc_mark_reloced(1)[OF wf0 rin nr0, of R ρ "ptr_val tgt"] g(2) by (simp add: aslot_def)
  define fl where "fl = (if reason ∈ R then 1 else 0 :: 8 word)"
  have rvin: "rsn c ! v ∈ arefs S0" using rin rn by simp
  show ?thesis
    unfolding tr_reason_def
    using False apply (simp add: cref_undef_def del: One_nat_def)
    apply runs_to_vcg
    apply (simp add: gc nn del: One_nat_def)
    apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
    subgoal premises A for d ptr vs
      apply (rule runs_to_weaken[OF w8_stack_wrapG[OF g(1) g(3) A(2), where R="trR p tgt S0 R ρ c v reason reasons"]])
        defer
        apply (erule (2) trR_frame)
       subgoal premises Q for r t
       proof -
         have st: "gstep p tgt u0 {} (heap_w8.stack_ptr_release 1 ptr t)"
           and R: "trR p tgt S0 R ρ c v reason reasons r (heap_w8.stack_ptr_release 1 ptr t)" using Q by simp_all
         have rv: "root_ptr_valid (heap_typing t) ptr" using Q[THEN conjunct1, rule_format, of 0] by simp
         show ?thesis using R st False rv unfolding trR_def gdead_def by auto
       qed
      subgoal premises P for s1
      proof -
        have r1: "solver_rep s1 p c" and sf1: "sfp s1 p = sfp u0 p" and a1: "arena_rep s1 tgt T"
          and af1: "arena_fp s1 tgt = arena_fp u0 tgt" and vp: "IS_VALID(8 word) s1 ptr" and lo: "sloc s1 p (ptr_span ptr)"
          and dp: "ptr_span ptr ∩ arena_fp s1 tgt = {}" and fr1: "lframe (ptr_span ptr) u0 s1"
          using P by simp_all
        have G1: "gst p tgt S0 R ρ T c s1" using G r1 sf1 a1 af1 by (simp add: gst_def)
        have dps: "ptr_span ptr ∩ sfp s1 p = {}" using lo by (auto simp: sloc_def)
        have dcv: "ptr_span (cvp p CReasons) ∩ ptr_span ptr = {}"
          using dps cvp_struct[of p CReasons] span_sfp[of p s1] by blast
        have rs1: "MsCRefVec_C.data_C (heap_MsCRefVec_C s1 (cvp p CReasons)) = reasons"
          using heap_MsCRefVec_C_lframe'[OF fr1 dcv] rs by simp
        have RL: "ms_arena_relocated' (sar p) reason s1 = Some fl"
          using ms_arena_relocated'_spec[OF solver_rep_arena[OF r1] wfc, of reason] rin' rlc by (simp add: fl_def)
        define s2 where "s2 = heap_w8_update (λh. h(ptr := fl)) s1"
        have f12: "lframe (ptr_span ptr) s1 s2" unfolding s2_def by (rule lframe_heap_w8_upd0) simp
        have G2: "gst p tgt S0 R ρ T c s2" and sf2: "sfp s2 p = sfp s1 p" and af2: "arena_fp s2 tgt = arena_fp s1 tgt"
          using gst_frame[OF G1 f12] dps dp by blast+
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
        note BR = tr_reloc_branch[OF _ wf0 nr0 v rvin _ var, folded rn]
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
          note LK = ms_solver_locked'_frame[OF G2[unfolded gst_def, THEN conjunct1] wfc lr vp2 lo2 lko]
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
              have r2: "solver_rep s2 p c" and a2: "arena_rep s2 tgt T" using G2 by (simp_all add: gst_def)
              have dB: "B ∩ (sfp s2 p ∪ arena_fp s2 tgt) = {}"
                using b(1) solver_rep_stack_disj[OF r2] arena_rep_stack_disj[OF a2] by blast
              have dX: "(B ∪ ptr_span ptr) ∩ (sfp s2 p ∪ arena_fp s2 tgt) = {}" using dB dps dp sf2 af2 by blast
              have G3: "gst p tgt S0 R ρ T c t3" and sf3: "sfp t3 p = sfp s2 p" and af3: "arena_fp t3 tgt = arena_fp s2 tgt"
                using gst_frame[OF G2 b(2) dX] by blast+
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

definition rsn_upto :: "cst ⇒ (32 word ⇒ 32 word) ⇒ nat ⇒ 32 word list" where
  "rsn_upto c ρ k = map (λv. if v ∈ lit_var ` set (take k (trail c)) ∧ rsn c ! v ≠ cref_undef then ρ (rsn c ! v) else rsn c ! v)
                      [0..<length (rsn c)]"

definition trr :: "cst ⇒ nat ⇒ 32 word set" where
  "trr c k = {rsn c ! lit_var l |l. l ∈ set (take k (trail c)) ∧ rsn c ! lit_var l ≠ cref_undef}"

lemma rsn_upto_0: "rsn_upto c ρ 0 = rsn c"
  by (simp add: rsn_upto_def map_nth)

lemma rsn_upto_len[simp]: "length (rsn_upto c ρ k) = length (rsn c)"
  by (simp add: rsn_upto_def)

lemma rsn_upto_all: "length (trail c) ≤ k ⟹ rsn_upto c ρ k = reloc_rsn c ρ"
  by (simp add: rsn_upto_def reloc_rsn_def)

lemma trr_0[simp]: "trr c 0 = {}"
  by (simp add: trr_def)

lemma rsn_upto_cur:
  assumes "k < length (trail c)" "distinct (map lit_var (trail c))" "lit_var (trail c ! k) < length (rsn c)"
  shows "rsn_upto c ρ k ! lit_var (trail c ! k) = rsn c ! lit_var (trail c ! k)"
proof -
  have "lit_var (trail c ! k) ∉ lit_var ` set (take k (trail c))"
  proof
    assume "lit_var (trail c ! k) ∈ lit_var ` set (take k (trail c))"
    then obtain j where j: "j < k" "lit_var (trail c ! j) = lit_var (trail c ! k)"
      using assms(1) by (auto simp: in_set_conv_nth)
    then show False using assms(1,2) nth_eq_iff_index_eq[of "map lit_var (trail c)" j k] by simp
  qed
  then show ?thesis using assms(3) by (simp add: rsn_upto_def)
qed

lemma rsn_upto_step:
  assumes k: "k < length (trail c)" and d: "distinct (map lit_var (trail c))" and v: "lit_var (trail c ! k) < length (rsn c)"
    and ag: "∀x∈trr c k. ρ'' x = ρ' x"
  defines "w ≡ lit_var (trail c ! k)"
  shows "rsn c ! w = cref_undef ⟹ rsn_upto c ρ'' (Suc k) = rsn_upto c ρ' k ∧ trr c (Suc k) = trr c k"
    "rsn c ! w ≠ cref_undef ⟹ (rsn_upto c ρ' k)[w := ρ'' (rsn c ! w)] = rsn_upto c ρ'' (Suc k) ∧
       trr c (Suc k) = insert (rsn c ! w) (trr c k)"
proof -
  have tk: "take (Suc k) (trail c) = take k (trail c) @ [trail c ! k]" using k by (simp add: take_Suc_conv_app_nth)
  have tr: "trr c (Suc k) = trr c k ∪ (if rsn c ! w ≠ cref_undef then {rsn c ! w} else {})"
    unfolding trr_def tk w_def by auto
  have e: "(if x ∈ lit_var ` set (take k (trail c)) ∧ rsn c ! x ≠ cref_undef then ρ'' (rsn c ! x) else rsn c ! x) =
           (if x ∈ lit_var ` set (take k (trail c)) ∧ rsn c ! x ≠ cref_undef then ρ' (rsn c ! x) else rsn c ! x)" for x
    using ag unfolding trr_def by auto
  show "rsn c ! w = cref_undef ⟹ rsn_upto c ρ'' (Suc k) = rsn_upto c ρ' k ∧ trr c (Suc k) = trr c k"
  proof
    assume u: "rsn c ! w = cref_undef"
    show "rsn_upto c ρ'' (Suc k) = rsn_upto c ρ' k"
    proof (rule nth_equalityI)
      fix x assume x: "x < length (rsn_upto c ρ'' (Suc k))"
      then have x': "x < length (rsn c)" by simp
      show "rsn_upto c ρ'' (Suc k) ! x = rsn_upto c ρ' k ! x"
        using x' e[of x] u unfolding rsn_upto_def tk w_def by (cases "x = lit_var (trail c ! k)") auto
    qed simp
    show "trr c (Suc k) = trr c k" using tr u by simp
  qed
  assume nu: "rsn c ! w ≠ cref_undef"
  have "(rsn_upto c ρ' k)[w := ρ'' (rsn c ! w)] = rsn_upto c ρ'' (Suc k)"
  proof (rule nth_equalityI)
    fix x assume x: "x < length ((rsn_upto c ρ' k)[w := ρ'' (rsn c ! w)])"
    then have x': "x < length (rsn c)" by simp
    show "(rsn_upto c ρ' k)[w := ρ'' (rsn c ! w)] ! x = rsn_upto c ρ'' (Suc k) ! x"
      using x' e[of x] nu unfolding rsn_upto_def tk w_def by (cases "x = lit_var (trail c ! k)") auto
  qed simp
  then show "(rsn_upto c ρ' k)[w := ρ'' (rsn c ! w)] = rsn_upto c ρ'' (Suc k) ∧
       trr c (Suc k) = insert (rsn c ! w) (trr c k)" using tr nu by simp
qed

lemma sdiv2_nonneg': "0 ≤ (l::int) ⟹ l sdiv 2 = l div 2"
  by (simp add: signed_divide_int_def sgn_if)

lemma lit_word_conv:
  assumes "0 ≤ l" "l < 2^31"
  shows "SCAST(32 signed → 64) ((word_of_int l :: 32 signed word) sdiv 2) = of_nat (lit_var l)"
    "l sdiv 2 = int (lit_var l)" "uint (of_nat (lit_var l) :: 64 word) = int (lit_var l)"
proof -
  have wsd: "(word_of_int l :: 32 signed word) sdiv 2 = word_of_int (l div 2)"
  proof -
    have "sint (word_of_int l :: 32 signed word) = l" by (rule sint_of_int_eq) (use assms in simp_all)
    then show ?thesis using assms by (simp add: sdiv_word_def sdiv2_nonneg')
  qed
  have b: "- (2^31) ≤ l div 2" "l div 2 < 2^31" using assms by simp_all
  have "SCAST(32 signed → 64) (word_of_int (l div 2)) = (word_of_int (l div 2) :: 64 word)" by (rule scast_wi[OF b])
  moreover have "(word_of_int (l div 2) :: 64 word) = of_nat (nat (l div 2))" using assms by simp
  ultimately show "SCAST(32 signed → 64) ((word_of_int l :: 32 signed word) sdiv 2) = of_nat (lit_var l)"
    using wsd by (simp add: lit_var_def)
  show "l sdiv 2 = int (lit_var l)" using assms by (simp add: sdiv2_nonneg' lit_var_def)
  have "lit_var l < 2^64" using assms by (simp add: lit_var_def)
  then show "uint (of_nat (lit_var l) :: 64 word) = int (lit_var l)"
    by (simp add: uint_nat unat_of_nat_eq)
qed

lemma tr_loop_spec:
  assumes G: "gst p tgt S0 R ρ T c u0" and wf0: "arena_wf S0" and nr0: "∀s∈set (a_slots S0). ¬ s_reloced s"
    and lr: "length (rsn c) = nv c" and la: "length (ass c) = nv c" and nf: "¬ failed c"
    and tv: "∀l∈set (trail c). valid_lit (nv c) l" and td: "distinct (map lit_var (trail c))"
    and rok: "∀l∈set (trail c). rsn c ! lit_var l ≠ cref_undef ⟶ rsn c ! lit_var l ∈ arefs S0 ∧
               clits c (rsn c ! lit_var l) ≠ [] ∧ clits c (rsn c ! lit_var l) ! 0 = l ∧ lbool_eq (lit_value (ass c) l) 0"
    and rs: "reasons = MsCRefVec_C.data_C (heap_MsCRefVec_C u0 (cvp p CReasons))"
  shows "tr_loop p tgt reasons ∙ u0 ⦃λr u. (∀e. r = Exn e ⟶ e = 0 ∧ gdead p tgt u0 u) ∧
     (∀i. r = Result i ⟶ (∃R' ρ' T'. gst p tgt S0 R' ρ' T'
          ((c⦇rsn := reloc_rsn c ρ'⦈)⦇ar := gc_mark S0 R' ρ' (ptr_val tgt)⦈) u ∧
        R' = R ∪ trr c (length (trail c)) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
        MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons))⦄"
proof -
  let ?L = "trail c" and ?own = "ptr_val tgt"
  let ?ci = "λρ' R' k. (c⦇rsn := rsn_upto c ρ' k⦈)⦇ar := gc_mark S0 R' ρ' ?own⦈"
  define I where "I ≡ λ(i::64 word) u. ∃R' ρ' T'. gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u ∧ unat i ≤ length ?L ∧
     R' = R ∪ trr c (unat i) ∧ (∀x∈R. ρ' x = ρ x) ∧ gstep p tgt u0 {} u ∧
     MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
  have I0: "I 0 u0"
  proof -
    have "?ci ρ R 0 = c" using G by (simp add: gst_def rsn_upto_0)
    then show ?thesis unfolding I_def using G rs by (intro exI[of _ R] exI[of _ ρ] exI[of _ T]) simp
  qed
  show ?thesis
    unfolding tr_loop_def
    apply (rule runs_to_whileLoop_exn'[where
           I="λr u. (∀i. r = Result i ⟶ I i u) ∧ (∀e. r = Exn e ⟶ e = (0::8 word) ∧ gdead p tgt u0 u)" and
           R="measure (λ(i::64 word, u). length ?L - unat i)"])
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ trr c (unat i)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
        using P(1) unfolding I_def by blast
      let ?c = "?ci ρ' R' (unat i)"
      have rep: "solver_rep u p ?c" using ii(1) by (simp add: gst_def)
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
          have "aclause (gc_mark S0 R' ρ' ?own) ?r = aclause S0 ?r" by (rule gc_mark_aclause[OF wf0 ro(1)])
          moreover have "ar c = gc_mark S0 R ρ ?own" using G by (simp add: gst_def)
          moreover have "aclause (gc_mark S0 R ρ ?own) ?r = aclause S0 ?r" by (rule gc_mark_aclause[OF wf0 ro(1)])
          ultimately show ?thesis by (simp add: clits_def cl_def)
        qed
        have "lk_ok ?c ?r" using ro cl nf l0 lv G by (simp add: lk_ok_def gst_def)
        moreover have "lk_val ?c ?r" using ro cl rcur nu by (simp add: lk_val_def)
        ultimately show "?r ∈ arefs S0 ∧ (?r ∉ R' ⟶ lk_ok ?c ?r ∧ lk_val ?c ?r)" using ro by simp
      qed
      have v': "?v < length (rsn ?c)" using vr by simp
      have lr': "length (rsn ?c) = nv ?c" using lr by simp
      have rn: "?r = rsn ?c ! ?v" using rcur by simp
      note TRS = tr_reason_spec[OF ii(1) wf0 nr0 v' lr' ii(6)[symmetric] LC(3) rn, folded rn, OF ok']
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
            obtain R'' ρ'' T'' where o: "gst p tgt S0 R'' ρ'' T''
                 ((if ?r = cref_undef then ?c else cupd CReasons (λxs. xs[?v := ρ'' ?r]) ?c)⦇ar := gc_mark S0 R'' ρ'' ?own⦈) t"
                "R'' = (if ?r = cref_undef then R' else insert ?r R')" "∀x∈R'. ρ'' x = ρ' x" "gstep p tgt u {} t"
                "MsCRefVec_C.data_C (heap_MsCRefVec_C t (cvp p CReasons)) = reasons"
              using Q Res by blast
            have gs0: "gstep p tgt u0 {} t" by (rule gstep_trans[OF ii(5) o(4)])
            note ST = rsn_upto_step[OF lt td vr ag[OF o(3)]]
            have st: "gst p tgt S0 R'' ρ'' T'' (?ci ρ'' R'' (Suc (unat i))) t ∧ R'' = R ∪ trr c (Suc (unat i))"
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
            moreover have "IS_VALID(MsSolver_C) t p" using o(1) by (auto simp: gst_def intro: solver_rep_valid)
            ultimately show ?thesis using M
              by runs_to_vcg
          qed
          done
        done
    qed
    subgoal premises P for i u
    proof -
      obtain R' ρ' T' where ii: "gst p tgt S0 R' ρ' T' (?ci ρ' R' (unat i)) u" "unat i ≤ length ?L"
          "R' = R ∪ trr c (unat i)" "∀x∈R. ρ' x = ρ x" "gstep p tgt u0 {} u"
          "MsCRefVec_C.data_C (heap_MsCRefVec_C u (cvp p CReasons)) = reasons"
        using P(1) unfolding I_def by blast
      have rep: "solver_rep u p (?ci ρ' R' (unat i))" using ii(1) by (simp add: gst_def)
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

section ‹‹ms_solver_reloc_all››

lemma gc_mark_empty[simp]: "gc_mark S {} ρ own = S"
proof -
  have "gmk {} ρ own = (λs. s)" by (rule ext) (simp add: gmk_def)
  then show ?thesis by (simp add: gc_mark_def)
qed

lemma gdead_trans: "gdead p tgt t u ⟹ gstep p tgt s {} t ⟹ gdead p tgt s u"
  unfolding gdead_def by (blast intro: gstep_trans)

lemma W5_db_arefs': "W5 c ⟹ db_refs c ⊆ arefs (ar c)"
proof
  fix r assume w: "W5 c" and r: "r ∈ db_refs c"
  have "{r. alive (ar c) r} = db_refs c" using w by (simp add: W5_def)
  then have "alive (ar c) r" using r by blast
  then show "r ∈ arefs (ar c)" by (simp add: alive_def)
qed

lemma wrs_db:
  assumes wf: "solver_wf c" and nd: "∀x<2 * nv c. ¬ snd (cst.wl c ! x)"
  shows "wrs (cst.wl c) ⊆ db_refs c"
proof
  fix r assume "r ∈ wrs (cst.wl c)"
  then obtain y w where y: "y ∈ set (cst.wl c)" "w ∈ set (fst y)" "r = wref w" by (auto simp: wrs_def)
  then obtain x where "x < length (cst.wl c)" "y = cst.wl c ! x" by (auto simp: in_set_conv_nth)
  then have x: "x < length (cst.wl c)" "w ∈ set (fst (cst.wl c ! x))" "r = wref w" using y by simp_all
  have "length (cst.wl c) = 2 * nv c" using solver_wfD(1)[OF wf] by (simp add: W0_def)
  then show "r ∈ db_refs c" using clean_watchers_live(1)[OF wf nd _ x(2)] x by simp
qed

lemma trail_rsn_facts:
  assumes wf: "solver_wf c" and l: "l ∈ set (trail c)" and nu: "rsn c ! lit_var l ≠ cref_undef"
  shows "rsn c ! lit_var l ∈ db_refs c" "clits c (rsn c ! lit_var l) ≠ []"
    "clits c (rsn c ! lit_var l) ! 0 = l" "lbool_eq (lit_value (ass c) l) 0"
proof -
  note w = solver_wfD[OF wf]
  obtain i where i: "i < length (trail c)" "l = trail c ! i" using l by (auto simp: in_set_conv_nth)
  have w4: "W4_at c i" using w(5) i(1) by (simp add: W4_alt)
  show r: "rsn c ! lit_var l ∈ db_refs c" "clits c (rsn c ! lit_var l) ! 0 = l"
    using w4 nu i(2) by (simp_all add: W4_at_def)
  have "2 ≤ length (clits c (rsn c ! lit_var l))" using w(6) r(1) unfolding W5_def by blast
  then show "clits c (rsn c ! lit_var l) ≠ []" by auto
  have v: "valid_lit (nv c) l" using w(2) l by (simp add: W1_def)
  show "lbool_eq (lit_value (ass c) l) 0" using L_VAL(1)[OF w(1) w(2) v] l by (simp add: true_lit_def)
qed

lemma trr_db: "solver_wf c ⟹ trr c k ⊆ db_refs c"
  using trail_rsn_facts(1) by (auto simp: trr_def dest: in_set_takeD)

lemma trr_upd[simp]: "trr (c⦇cst.wl := W⦈) k = trr c k" "trr (c⦇ar := A⦈) k = trr c k"
  by (simp_all add: trr_def)

lemma reloc_rsn_upd[simp]: "reloc_rsn (c⦇cst.wl := W⦈) ρ = reloc_rsn c ρ" "reloc_rsn (c⦇ar := A⦈) ρ = reloc_rsn c ρ"
  by (simp_all add: reloc_rsn_def)

lemma reloc_wl_cong: "∀x∈wrs W. ρ x = ρ' x ⟹ reloc_wl ρ W = reloc_wl ρ' W"
  unfolding reloc_wl_def wrs_def by (auto simp: apfst_def map_prod_def split_beta intro!: map_cong)

lemma reloc_rsn_cong: "∀x∈trr c (length (trail c)). ρ x = ρ' x ⟹ reloc_rsn c ρ = reloc_rsn c ρ'"
  unfolding reloc_rsn_def trr_def by (auto intro!: map_cong)

lemma ms_solver_reloc_all'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and rt: "arena_rep s tgt (empty_arena False)" and dt: "arena_fp s tgt ∩ sfp s p = {}"
  shows "ms_solver_reloc_all' p tgt ∙ s ⦃λr t. (r = Result 0 ∧ gdead p tgt s t) ∨
     (r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧
         solver_rep t p ((garbage_collect_eff cs ρ B)⦇ar := gc_mark (ar cs) (db_refs cs) ρ (ptr_val tgt)⦈) ∧
         arena_rep t tgt B ∧ arena_fp t tgt ∩ sfp t p = {} ∧ gstep p tgt s {} t))⦄"
proof -
  note w = solver_wfD[OF wf]
  have nf: "¬ failed cs" using w(1) by (simp add: W0_def)
  have fr: "failed_C (heap_MsSolver_C s p) = 0" using bcp_failed_read[OF rep] nf by simp
  have ne: "tgt ≠ sar p"
  proof
    assume e: "tgt = sar p"
    have "ptr_span (sar p) ⊆ sfp s p" using fspan_sub[of p CAr] span_sfp[of p s] by auto
    moreover have "ptr_span tgt ⊆ arena_fp s tgt" by (rule arena_span_sub)
    ultimately show False using e dt ptr_span_self[of tgt] by blast
  qed
  show ?thesis
    unfolding ra_unf
    apply runs_to_vcg
    subgoal using solver_rep_valid[OF rep] .
    subgoal using fr ne by simp
    apply (rule runs_to_weaken[OF ms_solver_clean_all_watches'_wf[OF rep wf]])
    subgoal premises P for r t
    proof -
      let ?c1 = "clean_all_eff cs"
      have r1: "r = Result 1" "solver_rep t p ?c1" "solver_wf ?c1" "dirties ?c1 = []" "α ?c1 = α cs" "sstep s p {} t"
        using P by simp_all
      obtain B where b: "sfresh s (sfp s p) B" "lframe (sfp s p ∪ B) s t" "sfp t p ⊆ sfp s p ∪ B"
        using r1(6) by (auto simp: sstep_def)
      have a1: "arena_rep t tgt (empty_arena False) ∧ arena_fp t tgt = arena_fp s tgt ∧ B ∩ arena_fp t tgt = {}"
        by (rule arena_rep_frame_sfresh[OF rt b(2) b(1)]) (use dt in blast)
      have dt1: "arena_fp t tgt ∩ sfp t p = {}" using a1 b(3) dt by blast
      have gs1: "gstep p tgt s {} t" by (rule gstep_sstep[OF r1(6) _ rt dt]) (use a1 in simp_all)
      have G1: "gst p tgt (ar ?c1) {} id (empty_arena False) ?c1 t"
        using r1(2) a1 dt1 relinv_init by (simp add: gst_def)
      obtain W where W: "?c1 = cs⦇cst.wl := W, dirties := []⦈" by (rule clean_all_form[OF wf])
      note w1 = solver_wfD[OF r1(3)]
      have nd: "∀x<2 * nv ?c1. ¬ snd (cst.wl ?c1 ! x)"
      proof (intro allI impI)
        fix x assume "x < 2 * nv ?c1"
        then have "x < 2 * nv cs" by (simp add: W)
        then show "¬ snd (cst.wl ?c1 ! x)" using spec[OF clean_all_wf(2)[OF wf], of x] by simp
      qed
      let ?S0 = "ar ?c1" and ?own = "ptr_val tgt"
      have wf0: "arena_wf ?S0" and nr0: "∀s∈set (a_slots ?S0). ¬ s_reloced s" using w1(6) by (simp_all add: W5_def)
      have dbA: "db_refs ?c1 ⊆ arefs ?S0" by (rule W5_db_arefs'[OF w1(6)])
      have L1: "wrs (cst.wl ?c1) ⊆ arefs ?S0" using wrs_db[OF r1(3) nd] dbA by blast
      have db: "db_refs ?c1 = db_refs cs" "ar ?c1 = ar cs" using W by (simp_all add: db_refs_def)
      show ?thesis
        using r1(1)
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF wl_loop_spec[OF G1 wf0 nr0 L1 refl]])
        subgoal premises Q for r2 t2
          apply (rule conjI)
          prefer 2
          subgoal using Q(2) gdead_trans[OF _ gs1] by auto
          apply (intro allI impI)
          subgoal premises Res2 for v2
          proof -
            obtain R1 ρ1 T1 where o2: "gst p tgt ?S0 R1 ρ1 T1
                ((?c1⦇cst.wl := reloc_wl ρ1 (cst.wl ?c1)⦈)⦇ar := gc_mark ?S0 R1 ρ1 ?own⦈) t2"
                "R1 = wrs (cst.wl ?c1)" "gstep p tgt t {} t2"
              using Q(2) Res2 by auto
            let ?c2 = "(?c1⦇cst.wl := reloc_wl ρ1 (cst.wl ?c1)⦈)⦇ar := gc_mark ?S0 R1 ρ1 ?own⦈"
            have gs2: "gstep p tgt s {} t2" by (rule gstep_trans[OF gs1 o2(3)])
            have lr2: "length (rsn ?c2) = nv ?c2" and la2: "length (ass ?c2) = nv ?c2" and nf2: "¬ failed ?c2"
              using w1(1) by (simp_all add: W0_def)
            have tv2: "∀l∈set (trail ?c2). valid_lit (nv ?c2) l" using w1(2) by (simp add: W1_def)
            have td2: "distinct (map lit_var (trail ?c2))" using W1_distinct[OF w1(2)] by simp
            have cl2: "clits ?c2 r = clits ?c1 r" if "r ∈ arefs ?S0" for r
              using wf0 that by (simp add: clits_def cl_def)
            have rok2: "∀l∈set (trail ?c2). rsn ?c2 ! lit_var l ≠ cref_undef ⟶ rsn ?c2 ! lit_var l ∈ arefs ?S0 ∧
                 clits ?c2 (rsn ?c2 ! lit_var l) ≠ [] ∧ clits ?c2 (rsn ?c2 ! lit_var l) ! 0 = l ∧
                 lbool_eq (lit_value (ass ?c2) l) 0"
            proof (intro ballI impI)
              fix l assume l: "l ∈ set (trail ?c2)" and nu: "rsn ?c2 ! lit_var l ≠ cref_undef"
              then have l': "l ∈ set (trail ?c1)" "rsn ?c1 ! lit_var l ≠ cref_undef" by simp_all
              note F = trail_rsn_facts[OF r1(3) l']
              have ra: "rsn ?c1 ! lit_var l ∈ arefs ?S0" using F(1) dbA by blast
              show "rsn ?c2 ! lit_var l ∈ arefs ?S0 ∧ clits ?c2 (rsn ?c2 ! lit_var l) ≠ [] ∧
                    clits ?c2 (rsn ?c2 ! lit_var l) ! 0 = l ∧ lbool_eq (lit_value (ass ?c2) l) 0"
                using F(2-4) ra cl2[OF ra] by simp
            qed
            have v2: "IS_VALID(MsSolver_C) t2 p" using o2(1) by (auto simp: gst_def intro: solver_rep_valid)
            show ?thesis
              apply runs_to_vcg
              subgoal by (rule v2)
              apply (rule runs_to_weaken[OF tr_loop_spec[OF o2(1) wf0 nr0 lr2 la2 nf2 tv2 td2 rok2 refl, unfolded cvname.simps]])
              subgoal premises Q3 for r3 t3
                apply (rule conjI)
                prefer 2
                subgoal using Q3 gdead_trans[OF _ gs2] by auto
                apply (intro allI impI)
                subgoal premises Res3 for v3
                proof -
                  obtain R2 ρ2 T2 where o3: "gst p tgt ?S0 R2 ρ2 T2 ((?c2⦇rsn := reloc_rsn ?c2 ρ2⦈)⦇ar := gc_mark ?S0 R2 ρ2 ?own⦈) t3"
                      "R2 = R1 ∪ trr ?c2 (length (trail ?c2))" "∀x∈R1. ρ2 x = ρ1 x" "gstep p tgt t2 {} t3"
                    using Q3 Res3 by auto
                  let ?c3 = "(?c2⦇rsn := reloc_rsn ?c2 ρ2⦈)⦇ar := gc_mark ?S0 R2 ρ2 ?own⦈"
                  have gs3: "gstep p tgt s {} t3" by (rule gstep_trans[OF gs2 o3(4)])
                  have v3: "IS_VALID(MsSolver_C) t3 p" using o3(1) by (auto simp: gst_def intro: solver_rep_valid)
                  have L3: "set (cget CLearnts ?c3) ⊆ arefs ?S0" using dbA by (simp add: db_refs_def)
                  show ?thesis
                    apply runs_to_vcg
                    subgoal by (rule v3)
                    apply (rule runs_to_weaken[OF rt_loop_spec[OF o3(1) wf0 nr0 L3 refl, unfolded cvname.simps]])
                    subgoal premises Q4 for r4 t4
                      apply (rule conjI)
                      prefer 2
                      subgoal using Q4 gdead_trans[OF _ gs3] by auto
                      apply (intro allI impI)
                      subgoal premises Res4 for v4
                      proof -
                        obtain R3 ρ3 T3 where o4: "gst p tgt ?S0 R3 ρ3 T3
                            ((cupd CLearnts (λ_. map ρ3 (cget CLearnts ?c3)) ?c3)⦇ar := gc_mark ?S0 R3 ρ3 ?own⦈) t4"
                            "R3 = R2 ∪ set (cget CLearnts ?c3)" "∀x∈R2. ρ3 x = ρ2 x" "gstep p tgt t3 {} t4"
                          using Q4 Res4 by auto
                        let ?c4 = "(cupd CLearnts (λ_. map ρ3 (cget CLearnts ?c3)) ?c3)⦇ar := gc_mark ?S0 R3 ρ3 ?own⦈"
                        have gs4: "gstep p tgt s {} t4" by (rule gstep_trans[OF gs3 o4(4)])
                        have v4: "IS_VALID(MsSolver_C) t4 p" using o4(1) by (auto simp: gst_def intro: solver_rep_valid)
                        have L4: "set (cget CClauses ?c4) ⊆ arefs ?S0" using dbA by (simp add: db_refs_def)
                        show ?thesis
                          apply runs_to_vcg
                          subgoal by (rule v4)
                          apply (rule runs_to_weaken[OF rt_loop_spec[OF o4(1) wf0 nr0 L4 refl, unfolded cvname.simps]])
                          subgoal premises Q5 for r5 t5
                            apply (rule conjI)
                            prefer 2
                            subgoal using Q5 gdead_trans[OF _ gs4] by auto
                            apply (intro allI impI)
                            subgoal premises Res5 for v5
                            proof -
                              obtain R4 ρ4 T4 where o5: "gst p tgt ?S0 R4 ρ4 T4
                                  ((cupd CClauses (λ_. map ρ4 (cget CClauses ?c4)) ?c4)⦇ar := gc_mark ?S0 R4 ρ4 ?own⦈) t5"
                                  "R4 = R3 ∪ set (cget CClauses ?c4)" "∀x∈R3. ρ4 x = ρ3 x" "gstep p tgt t4 {} t5"
                                using Q5 Res5 by auto
                              have gs5: "gstep p tgt s {} t5" by (rule gstep_trans[OF gs4 o5(4)])
                              have trr1: "trr ?c1 (length (trail ?c1)) ⊆ db_refs ?c1" by (rule trr_db[OF r1(3)])
                              have wrs1: "wrs (cst.wl ?c1) ⊆ db_refs ?c1" by (rule wrs_db[OF r1(3) nd])
                              have R4e: "R4 = db_refs ?c1"
                                using o5(2) o4(2) o3(2) o2(2) trr1 wrs1 by (auto simp: db_refs_def)
                              have a43: "∀x∈R3. ρ4 x = ρ3 x" by (rule o5(3))
                              have a42: "∀x∈R2. ρ4 x = ρ2 x" using o5(3) o4(3) o4(2) by auto
                              have a41: "∀x∈R1. ρ4 x = ρ1 x" using a42 o3(3) o3(2) by auto
                              have e1: "reloc_wl ρ1 (cst.wl ?c1) = reloc_wl ρ4 (cst.wl ?c1)"
                                by (rule reloc_wl_cong) (use a41 o2(2) in auto)
                              have e2: "reloc_rsn ?c1 ρ2 = reloc_rsn ?c1 ρ4"
                                by (rule reloc_rsn_cong) (use a42 o3(2) in auto)
                              have e3: "map ρ3 (lrn ?c1) = map ρ4 (lrn ?c1)"
                                using a43 o4(2) by simp
                              have G5: "gst p tgt ?S0 R4 ρ4 T4 ((gc_reloc ?c1 ρ4 T4)⦇ar := gc_mark ?S0 R4 ρ4 ?own⦈) t5"
                                using o5(1) e1 e2 e3 by (simp add: gc_reloc_def)
                              have gm: "gc_map_ok cs ρ4 T4"
                                using G5 R4e db by (simp add: gst_def relinv_def gc_map_ok_def)
                              have "solver_rep t5 p ((garbage_collect_eff cs ρ4 T4)⦇ar := gc_mark (ar cs) (db_refs cs) ρ4 ?own⦈) ∧
                                    arena_rep t5 tgt T4 ∧ arena_fp t5 tgt ∩ sfp t5 p = {}"
                                using G5 R4e db by (simp add: gst_def garbage_collect_eff_def)
                              then show ?thesis using gm gs5 Res5 by auto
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

section ‹‹ms_solver_garbage_collect››

subsection ‹The stack-local target arena›

lemma arena_stack_acquire:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsArena_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsArena_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsArena_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have l0: "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  have "lframe (ptr_span p) s (heap_MsArena_C_map p (λ_. vs ! 0) (s⦇heap_typing := d⦈))"
    using lframe_trans[OF l0 lframe_heap_MsArena_C_map0[of p "s⦇heap_typing := d⦈" "λ_. vs ! 0"]] by simp
  then show ?thesis by (simp add: heap_MsArena_C.stack_ptr_acquire_def)
qed

lemma arena_stack_release_local:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsArena_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsArena_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsArena_C_map p (λ_. ZERO(MsArena_C)) u"
  have f1: "lframe (ptr_span p) u ?u'" by (rule lframe_heap_MsArena_C_map0)
  have rv: "root_ptr_valid (heap_typing u) p" using root_ptr_valid_cong[OF f(3)] ty by simp
  let ?f = "stack_releases 1 p (heap_typing u)"
  have fx: "⋀x. ?f x = (if x ∈ ptr_span p then heap_typing s x else heap_typing u x)"
    using f(4) by (simp add: stack_releases_def override_on_def)
  have tf: "typing_frame (ptr_span p) (heap_typing u) ?f"
    unfolding typing_frame_def
  proof (intro conjI allI impI)
    fix x assume "x ∉ ptr_span p" then show "?f x = heap_typing u x" using fx by simp
  next
    fix r a
    assume v: "valid_root_footprint (heap_typing u) a r ∨ valid_root_footprint ?f a r"
       and c: "∃x ∈ {a ..+ size_td r}. ?f x ≠ heap_typing u x"
    then obtain x where x: "x ∈ {a ..+ size_td r}" "?f x ≠ heap_typing u x" by blast
    have xp: "x ∈ ptr_span p" using x(2) fx by (auto split: if_splits)
    from v show "{a ..+ size_td r} ⊆ ptr_span p"
    proof
      assume v1: "valid_root_footprint (heap_typing u) a r"
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsArena_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsArena_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsArena_C)"
        using valid_root_footprint_disjnt_or_eq[OF v1 pr] by blast
      then show ?thesis by (simp add: size_of_tag)
    next
      assume v2: "valid_root_footprint ?f a r"
      have sb: "valid_root_footprint (heap_typing s) x (typ_uinfo_t TYPE(stack_byte))"
        using f(2) xp by (auto simp: stack_free_def root_ptr_valid_def)
      have sz1: "size_td (typ_uinfo_t TYPE(stack_byte)) = 1" by (simp add: size_of_tag[symmetric])
      have "valid_root_footprint ?f x (typ_uinfo_t TYPE(stack_byte))"
        using valid_root_footprint_cong[OF sb, of ?f] fx xp sz1 by (simp add: intvl_def)
      moreover have "¬ disjnt {a ..+ size_td r} {x ..+ size_td (typ_uinfo_t TYPE(stack_byte))}"
        using x(1) sz1 by (auto simp: disjnt_def intvl_def)
      ultimately have "a = x ∧ r = typ_uinfo_t TYPE(stack_byte)"
        using valid_root_footprint_disjnt_or_eq[OF v2] by blast
      then show ?thesis using xp sz1 by (simp add: intvl_def)
    qed
  qed
  have "lframe (ptr_span p) ?u' (?u'⦇heap_typing := ?f⦈)"
    by (rule lframe_typing_upd) (use tf in simp)
  then have L: "lframe (ptr_span p) u (?u'⦇heap_typing := ?f⦈)" using lframe_trans[OF f1] by fastforce
  have e1: "heap_typing_update (stack_releases 1 p) ?u' = ?u'⦇heap_typing := ?f⦈"
  proof -
    have "heap_typing_update g X = X⦇heap_typing := g (heap_typing X)⦈" for g X by (cases X) simp
    from this[of "stack_releases 1 p" ?u'] show ?thesis by (simp only: arena_map_simps)
  qed
  have e2: "heap_MsArena_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsArena_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

lemma ms_arena_init'_ut_vcg: "(⋀r t. unchanged_typing_on UNIV s t ⟹ Q r t) ⟹ ms_arena_init' a x ∙ s ?⦃Q⦄"
  by (rule runs_to_partial_weaken[OF ms_arena_init_unchanged_typing]) auto

lemma ms_arena_move'_tk:
  assumes rd: "arena_rep s dst B" and d: "ptr_span src ∩ arena_fp s dst = {}"
  shows "ms_arena_move' src dst ∙ s ?⦃λr t. tkeep src s t⦄"
proof -
  have RL: "(⋀r t. tkeep src s t ⟹ Q r t) ⟹ ms_arena_release' dst ∙ s ?⦃Q⦄" for Q
    by (rule runs_to_partial_of_runs_to, rule runs_to_weaken[OF ms_arena_release'_spec[OF rd]])
       (use d lframe_tkeep in blast)
  show ?thesis
    unfolding ms_arena_move'_def
    supply RL[runs_to_vcg] ms_arena_init'_ut_vcg[runs_to_vcg]
    apply runs_to_vcg
    by (auto simp: tkeep_def unchanged_typing_on_def equal_on_def)
qed

text ‹The frame of ‹ms_solver_garbage_collect›: acquiring the stack cell,
  ‹ms_arena_init›, ‹reloc_all› (‹gstep›), the final release or move, and
  releasing the cell compose to an ‹sstep› of the solver.›
lemma gc_sstep:
  assumes al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)"
    and L02: "lframe (ptr_span ptr) s s2" and sf2: "sfp s2 p = sfp s p" and af2: "arena_fp s2 ptr = ptr_span ptr"
    and G: "gstep p ptr s2 {} u"
    and fr: "lframe (sfp u p ∪ arena_fp u ptr) u t" and sft: "sfp t p ⊆ sfp u p ∪ arena_fp u ptr"
    and rt: "solver_rep t p c'" and tyt: "∀x∈ptr_span ptr. heap_typing t x = d x"
    and dt: "ptr_span ptr ∩ sfp t p = {}"
  shows "sstep s p {} (heap_MsArena_C.stack_ptr_release 1 ptr t) ∧
         lframe (ptr_span ptr) t (heap_MsArena_C.stack_ptr_release 1 ptr t) ∧
         solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t) p c' ∧
         sfp (heap_MsArena_C.stack_ptr_release 1 ptr t) p = sfp t p"
proof -
  let ?t' = "heap_MsArena_C.stack_ptr_release 1 ptr t"
  note sfa = stack_alloc_facts[OF al]
  obtain B1 where b: "sfresh s2 (sfp s2 p ∪ arena_fp s2 ptr) B1" "lframe (sfp s2 p ∪ arena_fp s2 ptr ∪ B1 ∪ {}) s2 u"
      "sfp u p ∪ arena_fp u ptr ⊆ sfp s2 p ∪ arena_fp s2 ptr ∪ B1"
    using G by (auto simp: gstep_def)
  have lr: "lframe (ptr_span ptr) t ?t'" by (rule arena_stack_release_local[OF al tyt])
  have R: "solver_rep ?t' p c' ∧ sfp ?t' p = sfp t p" by (rule solver_rep_frame[OF rt lr]) (use dt in blast)
  have L: "lframe (sfp s p ∪ (ptr_span ptr ∪ B1)) s ?t'"
  proof -
    have "lframe (ptr_span ptr ∪ (sfp s2 p ∪ arena_fp s2 ptr ∪ B1 ∪ {}) ∪ (sfp u p ∪ arena_fp u ptr) ∪ ptr_span ptr) s ?t'"
      by (rule lframe_trans[OF lframe_trans[OF lframe_trans[OF L02 b(2)] fr] lr])
    then show ?thesis by (rule lframe_mono) (use b(3) sf2 af2 in auto)
  qed
  have S: "sfresh s (sfp s p) (ptr_span ptr ∪ B1)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ ptr_span ptr ∪ B1"
    show "x ∈ sfp s p ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span ptr")
      case True then show ?thesis using sfa(2) by blast
    next
      case False
      then have xb: "x ∈ B1" and ty: "heap_typing s2 x = heap_typing s x"
        using x lframe_typing_out[OF L02] by auto
      have "x ∈ sfp s2 p ∪ arena_fp s2 ptr ∨ ¬ fst (heap_typing s2 x) ∨ x ∈ stack_free (heap_typing s2)"
        using b(1) xb by (simp add: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "x ∈ sfp s2 p ∪ arena_fp s2 ptr" then show ?thesis using False sf2 af2 by blast
      next
        assume "¬ fst (heap_typing s2 x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing s2)"
        then show ?thesis using stack_free_pt[of x "heap_typing s2" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have "sfp ?t' p ⊆ sfp s p ∪ (ptr_span ptr ∪ B1)" using R sft b(3) sf2 af2 by blast
  then have "sstep s p {} ?t'" using sstepI[OF L _ S, of "{}"] by simp
  then show ?thesis using lr R by blast
qed

subsection ‹The whole function›

lemma gc_scalars:
  assumes rep: "solver_rep s p cs"
  shows "sint (verbosity_C (heap_MsSolver_C s p)) = verbosity (cfg cs)"
    "(collect_hook_C (heap_MsSolver_C s p) ≠ NULL) = (coll_hook (hooks cs) ≠ 0)"
proof -
  note F = solver_rep_scalars_heap[OF rep, unfolded scalars_fields_def]
  show "sint (verbosity_C (heap_MsSolver_C s p)) = verbosity (cfg cs)" using F by blast
  have "ptr_val (collect_hook_C (heap_MsSolver_C s p)) = coll_hook (hooks cs)" using F by blast
  then show "(collect_hook_C (heap_MsSolver_C s p) ≠ NULL) = (coll_hook (hooks cs) ≠ 0)"
    by (cases "collect_hook_C (heap_MsSolver_C s p)") auto
qed

text ‹Configuration condition: no external collection hook (a call of the
  hook is outside the verified boundary).  The verbosity-2 report passes the
  byte counts through the total ‹ms_wrap_int›, so no bound on the arena size
  is needed.›
lemma ms_solver_garbage_collect'_spec_nv:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_garbage_collect' p ∙ s ⦃λr t. (r = Result 0 ∧ Dead t p ∧ sstep s p {} t) ∨
     (r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧ solver_rep t p (garbage_collect_eff cs ρ B) ∧ sstep s p {} t))⦄"
proof -
  note w = solver_wfD[OF wf]
  have nf: "¬ failed cs" using w(1) by (simp add: W0_def)
  note sc = gc_scalars[OF rep]
  show ?thesis
    unfolding ms_solver_garbage_collect'_def
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using bcp_failed_read[OF rep] nf by simp
    subgoal using sc(2) nh by simp
    subgoal premises P for d ptr vs
    proof -
      let ?s1 = "heap_MsArena_C.stack_ptr_acquire (Suc 0) vs ptr d s"
      have al: "(ptr, d) ∈ stack_allocs 1 𝒮 TYPE(MsArena_C) (heap_typing s)" using P(3) by simp
      note sfa = stack_alloc_facts[OF al]
      have A1: "lframe (ptr_span ptr) s ?s1" "heap_typing ?s1 = d" using arena_stack_acquire[OF al, of vs] by simp_all
      have dps: "ptr_span ptr ∩ sfp s p = {}" using solver_rep_stack_disj[OF rep] sfa(2) by blast
      have r1: "solver_rep ?s1 p cs ∧ sfp ?s1 p = sfp s p" by (rule solver_rep_frame[OF rep A1(1) dps])
      have v1: "IS_VALID(MsArena_C) ?s1 ptr" using core.root_ptr_valid_ptr_valid[OF sfa(3)] A1(2) by simp
      have rel1: "heap_MsArena_C.stack_ptr_release (Suc 0) = heap_MsArena_C.stack_ptr_release 1" by simp
      show ?thesis
        apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_arena_init_unchanged_typing ms_arena_init'_spec[OF v1]]])
        subgoal premises Q for r2 s2
        proof -
          have rv: "r2 = Result ()" by (cases r2) (simp_all add: default_unit_def)
          have i2: "arena_rep s2 ptr (empty_arena False)" and af2: "arena_fp s2 ptr = ptr_span ptr"
            and f12: "lframe (ptr_span ptr) ?s1 s2" using Q by simp_all
          have ty2: "heap_typing s2 = d" using Q A1(2) by (auto simp: unchanged_typing_on_def equal_on_def fun_eq_iff)
          have L02: "lframe (ptr_span ptr) s s2" using lframe_trans[OF A1(1) f12] by simp
          have r2: "solver_rep s2 p cs" and sf2: "sfp s2 p = sfp s p"
            using solver_rep_frame[OF r1[THEN conjunct1] f12] dps r1 by auto
          have dt2: "arena_fp s2 ptr ∩ sfp s2 p = {}" using af2 sf2 dps by simp
          have tyd: "⋀u. tkeep ptr s2 u ⟹ ∀x∈ptr_span ptr. heap_typing u x = d x"
            using ty2 by (simp add: tkeep_def)
          note RA = ms_solver_reloc_all'_spec[OF r2 wf i2 dt2]
          show ?thesis
            unfolding rv
            apply (simp only: case_exception_or_result_Result)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF RA])
            subgoal premises Q3 for r3 u
            proof -
              consider (fail) "r3 = Result 0" "gdead p ptr s2 u"
                | (ok) ρ B where "r3 = Result 1" "gc_map_ok cs ρ B"
                    "solver_rep u p ((garbage_collect_eff cs ρ B)⦇ar := gc_mark (ar cs) (db_refs cs) ρ (ptr_val ptr)⦈)"
                    "arena_rep u ptr B" "arena_fp u ptr ∩ sfp u p = {}" "gstep p ptr s2 {} u"
                using Q3 by blast
              then show ?thesis
              proof cases
                case fail
                obtain T where g: "Dead u p" "arena_rep u ptr T" "arena_fp u ptr ∩ sfp u p = {}" "gstep p ptr s2 {} u"
                  using fail(2) by (auto simp: gdead_def)
                obtain c' where cu: "solver_rep u p c'" using g(1) by (auto simp: Dead_def)
                show ?thesis
                  using fail(1)
                  apply simp
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF ms_arena_release'_spec_tk[OF g(2)]])
                  subgoal premises Q4 for r4 t
                  proof -
                    have rv4: "r4 = Result ()" by (cases r4) (simp_all add: default_unit_def)
                    have fr4: "lframe (arena_fp u ptr) u t" and k4: "tkeep ptr u t" using Q4 by simp_all
                    have rt: "solver_rep t p c' ∧ sfp t p = sfp u p"
                      by (rule solver_rep_frame[OF cu fr4]) (use g(3) in blast)
                    have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x"
                      using tyd[OF tkeep_trans[OF _ k4]] g(4) by (simp add: gstep_def)
                    have spu: "ptr_span ptr ⊆ arena_fp u ptr" by (rule arena_span_sub)
                    have dt: "ptr_span ptr ∩ sfp t p = {}" using rt g(3) spu by blast
                    have fr': "lframe (sfp u p ∪ arena_fp u ptr) u t" using fr4 by (rule lframe_mono) blast
                    have sft: "sfp t p ⊆ sfp u p ∪ arena_fp u ptr" using rt by blast
                    note GS = gc_sstep[OF al L02 sf2 af2 g(4) fr' sft rt[THEN conjunct1] tyt dt]
                    have dd: "Dead t p" by (rule Dead_frame[OF g(1) fr4]) (use g(3) in blast)
                    have dd': "Dead (heap_MsArena_C.stack_ptr_release 1 ptr t) p"
                      by (rule Dead_frame[OF dd GS[THEN conjunct2, THEN conjunct1]]) (use dt in blast)
                    have rvt: "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                    show ?thesis unfolding rv4
                      apply (simp only: case_exception_or_result_Result)
                      apply runs_to_vcg
                      unfolding rel1 using rvt dd' GS[THEN conjunct1] by blast+
                  qed
                  done
              next
                case ok
                let ?cu = "(garbage_collect_eff cs ρ B)⦇ar := gc_mark (ar cs) (db_refs cs) ρ (ptr_val ptr)⦈"
                have ru: "solver_rep u p ?cu" by (rule ok(3))
                have cfg: "cfg ?cu = cfg cs" using garbage_collect_sel(12)[OF wf] by simp
                note scu = gc_scalars[OF ru]
                have au: "arena_rep u (sar p) (ar ?cu)" by (rule solver_rep_arena[OF ru])
                have ww: "unat (words_C (arena_C (heap_MsSolver_C u p))) = a_words (ar cs)"
                  using au by (simp add: heap_MsSolver_C_comp_reads arena_rep_def)
                have spu: "ptr_span ptr ⊆ arena_fp u ptr" by (rule arena_span_sub)
                have dmv: "ptr_span ptr ∩ arena_fp u (sar p) = {}"
                  using ok(5) spu solver_arena_fp_sfp[of u p] by blast
                note MV = runs_to_partial_runs_to_fuse[OF ms_arena_move'_tk[OF au dmv] ms_arena_move'_solver[OF ru ok(4,5)]]
                have fin: "root_ptr_valid (heap_typing t) ptr ∧
                    sstep s p {} (heap_MsArena_C.stack_ptr_release 1 ptr t) ∧
                    solver_rep (heap_MsArena_C.stack_ptr_release 1 ptr t) p (garbage_collect_eff cs ρ B)"
                  if mv: "tkeep ptr u t ∧ solver_rep t p (?cu⦇ar := B⦈) ∧ arena_rep t ptr (empty_arena (a_xfield B)) ∧
                      arena_fp t ptr = ptr_span ptr ∧ lframe (sfp u p ∪ arena_fp u ptr) u t ∧
                      sfp t p ⊆ sfp u p ∪ (arena_fp u ptr - ptr_span ptr) ∧
                      (∀x ∈ arena_fp u (sar p) - ptr_span (sar p). ¬ fst (heap_typing t x))" for t
                proof -
                  have e: "?cu⦇ar := B⦈ = garbage_collect_eff cs ρ B"
                    by (simp add: garbage_collect_eff_def gc_reloc_def)
                  have rt: "solver_rep t p (garbage_collect_eff cs ρ B)" using mv e by simp
                  have tyt: "∀x∈ptr_span ptr. heap_typing t x = d x"
                    using tyd[OF tkeep_trans[OF _ conjunct1[OF mv]]] ok(6) by (simp add: gstep_def)
                  have dt: "ptr_span ptr ∩ sfp t p = {}" using mv ok(5) spu by blast
                  have fr: "lframe (sfp u p ∪ arena_fp u ptr) u t" using mv by blast
                  have sft: "sfp t p ⊆ sfp u p ∪ arena_fp u ptr" using mv by blast
                  note GS = gc_sstep[OF al L02 sf2 af2 ok(6) fr sft rt tyt dt]
                  have rvt: "root_ptr_valid (heap_typing t) ptr" using root_ptr_valid_cong[OF sfa(3)] tyt by simp
                  show ?thesis using GS rvt by blast
                qed
                have tail: "(λRes v. λt. return 1 ∙ t ⦃λr u. root_ptr_valid (heap_typing u) ptr ∧
                         (r = Result 0 ∧ Dead (heap_MsArena_C.stack_ptr_release (Suc 0) ptr u) p ∧
                            sstep s p {} (heap_MsArena_C.stack_ptr_release (Suc 0) ptr u) ∨
                          r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧
                            solver_rep (heap_MsArena_C.stack_ptr_release (Suc 0) ptr u) p (garbage_collect_eff cs ρ B) ∧
                            sstep s p {} (heap_MsArena_C.stack_ptr_release (Suc 0) ptr u)))⦄) r t"
                  if mv: "tkeep ptr u t ∧ solver_rep t p (?cu⦇ar := B⦈) ∧ arena_rep t ptr (empty_arena (a_xfield B)) ∧
                      arena_fp t ptr = ptr_span ptr ∧ lframe (sfp u p ∪ arena_fp u ptr) u t ∧
                      sfp t p ⊆ sfp u p ∪ (arena_fp u ptr - ptr_span ptr) ∧
                      (∀x ∈ arena_fp u (sar p) - ptr_span (sar p). ¬ fst (heap_typing t x))"
                  for r :: "(unit, unit) exception_or_result" and t
                proof -
                  have rr: "r = Result ()" by (cases r) (simp_all add: default_unit_def)
                  note F = fin[OF mv]
                  show ?thesis unfolding rr
                    apply (simp only: case_exception_or_result_Result)
                    apply runs_to_vcg
                    unfolding rel1 using F ok(2) by blast+
                qed
                show ?thesis
                  using ok(1)
                  supply ms_report_garbage_collection'_spec[THEN iffD2, runs_to_vcg] ms_wrap_int'_Some[simp]
                  apply simp
                  apply runs_to_vcg
                  subgoal by (rule solver_rep_valid[OF ru])
                  subgoal by (rule arena_rep_valid[OF ok(4)])
                  subgoal by (rule runs_to_weaken[OF MV], rule tail, assumption)
                  subgoal by (rule runs_to_weaken[OF MV], rule tail, assumption)
                  done
              qed
            qed
            done
        qed
        done
    qed
    done
qed

text ‹Old interface (premise ‹vb› unused; kept for downstream users).›
corollary ms_solver_garbage_collect'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
    and vb: "2 ≤ verbosity (cfg cs) ⟹ 4 * a_words (ar cs) ≤ 2147483647"
  shows "ms_solver_garbage_collect' p ∙ s ⦃λr t. (r = Result 0 ∧ Dead t p ∧ sstep s p {} t) ∨
     (r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧ solver_rep t p (garbage_collect_eff cs ρ B) ∧ sstep s p {} t))⦄"
  by (rule ms_solver_garbage_collect'_spec_nv[OF rep wf nh])

corollary ms_solver_garbage_collect'_wf_nv:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_garbage_collect' p ∙ s ⦃λr t. sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs ∧ ASM cs' = ASM cs ∧ DC cs' = DC cs ∧
                          (∃ρ B. gc_map_ok cs ρ B ∧ cs' = garbage_collect_eff cs ρ B))))⦄"
  apply (rule runs_to_weaken[OF ms_solver_garbage_collect'_spec_nv[OF rep wf nh]])
  apply (elim disjE conjE exE)
  subgoal by blast
  subgoal for r t ρ B using garbage_collect_wf[OF wf, of ρ B] by blast
  done

corollary ms_solver_garbage_collect'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
    and vb: "2 ≤ verbosity (cfg cs) ⟹ 4 * a_words (ar cs) ≤ 2147483647"
  shows "ms_solver_garbage_collect' p ∙ s ⦃λr t. sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs ∧ ASM cs' = ASM cs ∧ DC cs' = DC cs ∧
                          (∃ρ B. gc_map_ok cs ρ B ∧ cs' = garbage_collect_eff cs ρ B))))⦄"
  by (rule ms_solver_garbage_collect'_wf_nv[OF rep wf nh])

section ‹‹ms_solver_check_garbage››

text ‹The comparison ‹wasted > words · fraction› is computed by the opaque
  float unit; it only decides whether to collect.  A negative (or NaN)
  fraction is a FAIL.›
lemma ms_solver_check_garbage'_spec_nv:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_check_garbage' p fr ∙ s ⦃λr t. (r = Result 0 ∧ Dead t p ∧ sstep s p {} t) ∨
     (r = Result 1 ∧ t = s) ∨
     (r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧ solver_rep t p (garbage_collect_eff cs ρ B) ∧ sstep s p {} t))⦄"
proof -
  note w = solver_wfD[OF wf]
  have nf: "¬ failed cs" using w(1) by (simp add: W0_def)
  have fl: "failed_C (heap_MsSolver_C s p) = 0" using bcp_failed_read[OF rep] nf by simp
  have FA: "solver_fail' p ∙ s ⦃λr t. r = Result 0 ∧ Dead t p ∧ sstep s p {} t⦄"
  proof (rule runs_to_weaken[OF solver_fail'_spec[OF rep]], elim conjE)
    fix r t assume "r = Result 0" "Dead t p" "lframe (ptr_span p) s t" "sfp t p = sfp s p"
    moreover have "sstep s p {} t"
      by (rule sstepI[OF ‹lframe (ptr_span p) s t›, where B="{}" and X="{}"]) (use span_sfp[of p s] ‹sfp t p = sfp s p› in ‹auto simp: sfresh_def›)
    ultimately show "r = Result 0 ∧ Dead t p ∧ sstep s p {} t" by blast
  qed
  note GCS = ms_solver_garbage_collect'_spec_nv[OF rep wf nh]
  show ?thesis
    unfolding ms_solver_check_garbage'_def
    supply ms_real_from_uint64'_spec[THEN iffD2, OF allI, runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule solver_rep_valid[OF rep])
    subgoal using fl by simp
    subgoal by (rule runs_to_weaken[OF FA]) simp
    subgoal by (rule runs_to_weaken[OF GCS]) (auto simp: default_unit_def)
    done
qed

text ‹Old interface (premise ‹vb› unused; kept for downstream users).›
corollary ms_solver_check_garbage'_spec:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
    and vb: "2 ≤ verbosity (cfg cs) ⟹ 4 * a_words (ar cs) ≤ 2147483647"
  shows "ms_solver_check_garbage' p fr ∙ s ⦃λr t. (r = Result 0 ∧ Dead t p ∧ sstep s p {} t) ∨
     (r = Result 1 ∧ t = s) ∨
     (r = Result 1 ∧ (∃ρ B. gc_map_ok cs ρ B ∧ solver_rep t p (garbage_collect_eff cs ρ B) ∧ sstep s p {} t))⦄"
  by (rule ms_solver_check_garbage'_spec_nv[OF rep wf nh])

corollary ms_solver_check_garbage'_wf_nv:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
  shows "ms_solver_check_garbage' p fr ∙ s ⦃λr t. sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs ∧ ASM cs' = ASM cs ∧ DC cs' = DC cs ∧
                          (cs' = cs ∨ (∃ρ B. gc_map_ok cs ρ B ∧ cs' = garbage_collect_eff cs ρ B)))))⦄"
  apply (rule runs_to_weaken[OF ms_solver_check_garbage'_spec_nv[OF rep wf nh]])
  apply (elim disjE conjE exE)
  subgoal by blast
  subgoal using rep wf by (simp, intro exI[of _ cs]) simp
  subgoal for r t ρ B using garbage_collect_wf[OF wf, of ρ B] by blast
  done

corollary ms_solver_check_garbage'_wf:
  assumes rep: "solver_rep s p cs" and wf: "solver_wf cs"
    and nh: "coll_hook (hooks cs) = 0"
    and vb: "2 ≤ verbosity (cfg cs) ⟹ 4 * a_words (ar cs) ≤ 2147483647"
  shows "ms_solver_check_garbage' p fr ∙ s ⦃λr t. sstep s p {} t ∧ ((r = Result 0 ∧ Dead t p) ∨
     (r = Result 1 ∧ (∃cs'. solver_rep t p cs' ∧ solver_wf cs' ∧ α cs' = α cs ∧ ASM cs' = ASM cs ∧ DC cs' = DC cs ∧
                          (cs' = cs ∨ (∃ρ B. gc_map_ok cs ρ B ∧ cs' = garbage_collect_eff cs ρ B)))))⦄"
  by (rule ms_solver_check_garbage'_wf_nv[OF rep wf nh])

end
