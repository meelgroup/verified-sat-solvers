(* C-level specification of ms_simp_extend_model (c/minisat_simp.c;
   source simp/SimpSolver.cc extendModel), isabelle/SIMP_PLAN.md WP5f.

   The C loop refines the pure ext of theories/Simp_Model.thy exactly: on
   success the model vector of the base solver becomes
   ext (s_ecl ss) (model (sb ss)), where s_ecl ss is the word list of
   elimclauses.  The C fails (solver_fail) only on a malformed stack; for a
   well-formed one (ewf of the model length) it cannot fail.  A failed base
   returns false without any change. *)
theory Simp_Extend
  imports Simp_Basic
begin

section ‹Pure facts: the last record of a well-formed stack›

lemma ewf_last:
  assumes e: "ewf n W" and ne: "W ≠ []"
  defines "k ≡ unat (W ! (length W - 1))"
  shows "0 < k" "k < length W" "ewf n (take (length W - 1 - k) W)"
    "⋀i. length W - 1 - k ≤ i ⟹ i < length W - 1 ⟹ ∃l. W ! i = word_of_int l ∧ wlit l ∧ lit_var l < n"
proof -
  obtain Rs where W: "W = concat (map enc_rec Rs)" and rw: "∀R∈set Rs. rwf n R"
    using e by (auto simp: ewf_def ewf_recs_def)
  have "Rs ≠ []" using ne W by auto
  then obtain Rs' R where Rs: "Rs = Rs' @ [R]" by (cases Rs rule: rev_cases) auto
  let ?W' = "concat (map enc_rec Rs')"
  have W2: "W = ?W' @ map word_of_int R @ [of_nat (length R)]" using W Rs by (simp add: enc_rec_def)
  have rR: "rwf n R" using rw Rs by simp
  have lR: "length R < 2 ^ 32" "R ≠ []" using rR by (auto simp: rwf_def)
  have kR: "k = length R"
    unfolding k_def using W2 lR(1) by (simp add: nth_append unat_of_nat_eq)
  have lW: "length W = length ?W' + length R + 1" using W2 by simp
  show "0 < k" using kR lR by simp
  show "k < length W" using kR lW by simp
  have tk: "take (length W - 1 - k) W = ?W'" using W2 lW kR by simp
  show "ewf n (take (length W - 1 - k) W)"
    unfolding tk ewf_def ewf_recs_def using rw Rs by auto
  fix i assume i: "length W - 1 - k ≤ i" "i < length W - 1"
  have i': "length ?W' ≤ i" "i - length ?W' < length R" using i lW kR by simp_all
  have "W ! i = word_of_int (R ! (i - length ?W'))"
    using W2 i' by (simp add: nth_append)
  moreover have "R ! (i - length ?W') ∈ set R" using i' by simp
  ultimately show "∃l. W ! i = word_of_int l ∧ wlit l ∧ lit_var l < n"
    using rR by (auto simp: rwf_def)
qed

lemma ext_cur_take: "c ≤ length W ⟹ ext_cur (take c W) c M = ext_cur W c M"
  using ext_cur_prefix[of c "take c W" "drop c W" M] by simp

lemma ext_cur_step:
  assumes "0 < c" "unat (W ! (c - 1)) ≠ 0" "unat (W ! (c - 1)) ≤ c - 1"
  shows "ext_cur W c M =
           ext_cur W (c - 1 - unat (W ! (c - 1)))
             (if ∀i∈{c - unat (W ! (c - 1))..<c - 1}. lfalse M (W ! i)
              then M[unat (W ! (c - 1 - unat (W ! (c - 1))) div 2) :=
                       uint (W ! (c - 1 - unat (W ! (c - 1))) AND 1)]
              else M)"
  using assms by (subst ext_cur.simps) auto

section ‹Word facts›

lemma and1_eq1: "((w::32 word) AND 1 = 1) ⟷ (w AND 1 ≠ 0)"
  by (cases "even w") (simp_all add: and_one_eq even_iff_mod_2_eq_zero odd_iff_mod_2_eq_one)

lemma sint_and1: "sint ((w::32 word) AND 1) = uint (w AND 1)"
  by (rule sint_eq_uint) (simp add: msb_word_iff_bit bit_and_iff)

lemma ucast_woi_8: "UCAST(32 → 8) (word_of_int x) = (word_of_int x :: 8 word)"
  by (rule word_eqI) (auto simp: bit_simps)

lemma ucast_if01: "(UCAST(32 → 8) (if b then 1 else 0)) = (if b then 1 else 0)"
  by simp

lemma uint_ucast64: "uint (UCAST(32 → 64) x) = uint x"
  by (rule uint_up_ucast) (simp add: is_up)

lemma wlit_le: "wlit l ⟹ ¬ (0x7FFFFFFF :: 32 word) < word_of_int l"
  by (simp add: word_less_nat_alt unat_wlit) (auto simp: wlit_def)

lemma base_model_ptr: "PTR(MsIntVec_C) &(q→[''base_C'', ''model_C'']) = ivp (bp q) IModel"
  by (simp add: field_lvalue_def)

section ‹A loop rule for loops whose first state component is constant›

text ‹The loop state is ‹(x, i)› with ‹x› fixed on every normal iteration;
  exceptions are described by ‹K›.  Stating the invariant on ‹i› alone
  keeps ‹x› visible to the VCG after the loop.›
lemma runs_to_whileLoop_fst:
  fixes K :: "'e::default ⇒ 's ⇒ bool"
  assumes "wf R" "J i0 s0"
    and ex: "⋀i s. ¬ C (x, i) s ⟹ J i s ⟹ P (Result (x, i)) s"
    and exn: "⋀e s. (e ≠ default) ⟹ K e s ⟹ P (Exception e) s"
    and body: "⋀i s. C (x, i) s ⟹ J i s ⟹
       B (x, i) ∙ s ⦃λr t. ((∃i'. r = Result (x, i') ∧ J i' t) ∨ (∃e. r = Exception e ∧ e ≠ default ∧ K e t)) ∧
                            (∀b. r = Result b ⟶ ((b, t), (x, i), s) ∈ R)⦄"
  shows "whileLoop C B (x, i0) ∙ s0 ⦃P⦄"
  apply (rule runs_to_whileLoop[where R = R and
        I = "λr t. (∃i. r = Result (x, i) ∧ J i t) ∨ (∃e. r = Exception e ∧ e ≠ default ∧ K e t)"])
  using assms(1,2) apply simp_all
  subgoal for a s using ex by (cases a) auto
  subgoal for a s using exn by (auto simp: Result_eq_Exception)
  subgoal for a s using body by (cases a) auto
  done

section ‹A core step on the base, lifted to the simplifier›

lemma simp_rep_sstep:
  assumes r: "sr.simp_rep s q ss" and st: "sstep s (bp q) {} t" and b: "solver_rep t (bp q) cs'"
    and sd: "ssded q s t" and hk: "hooks cs' = hooks (sb ss)"
  shows "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ simp_step q s t"
proof -
  obtain B where fresh: "sfresh s (sfp s (bp q)) B" and fr: "lframe (sfp s (bp q) ∪ B ∪ {}) s t"
    and sub: "sfp t (bp q) ⊆ sfp s (bp q) ∪ B"
    using st by (auto simp: sstep_def)
  have hk': "coll_hook (hooks cs') ≠ 0 ⟶ coll_ctx (hooks cs') = ptr_val q"
    using sr.simp_rep_ctx[OF r] hk by simp
  note k = sr.simp_rep_core_step[OF r st b _ sd hk']
  have k': "sr.simp_rep t q (ss⦇sb := cs'⦈) ∧ sr.ssfp t q ⊆ sr.ssfp s q ∪ (sfp t (bp q) - sfp s (bp q))"
    using k by simp
  have "simp_step q s t"
    unfolding simp_step_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) B" by (rule sfresh_mono[OF fresh sr.sfp_ssfp order_refl])
    show "lframe (sr.ssfp s q ∪ B) s t" by (rule lframe_mono[OF fr]) (use sr.sfp_ssfp[of s q] in blast)
    show "sr.ssfp t q ⊆ sr.ssfp s q ∪ B" using k' sub by blast
  qed
  then show ?thesis using k' by blast
qed

section ‹‹ms_simp_extend_model››

lemma ms_simp_extend_model'_spec:
  assumes r: "sr.simp_rep s q ss"
  shows "ms_simp_extend_model' q ∙ s ⦃λr t.
     if failed (sb ss) then r = Result 0 ∧ t = s
     else (r = Result 1 ∧ sr.simp_rep t q (ss⦇sb := (sb ss)⦇model := ext (s_ecl ss) (model (sb ss))⦈⦈) ∧
           simp_step q s t) ∨
          (r = Result 0 ∧ ¬ ewf (length (model (sb ss))) (s_ecl ss) ∧
           (∃M'. sr.simp_rep t q (sfail (ss⦇sb := (sb ss)⦇model := M'⦈⦈))) ∧ sr.SDead t q ∧ simp_step q s t)⦄"
proof -
  let ?E = "s_ecl ss" and ?M0 = "model (sb ss)"
  let ?n = "length (model (sb ss))"
  let ?w = "heap_MsCRefVec_C s (secl q)"
  define ss' where "ss' M = ss⦇sb := (sb ss)⦇model := M⦈⦈" for M
  define EF where "EF t ⟷ ¬ ewf ?n ?E ∧ (∃M'. sr.simp_rep t q (sfail (ss' M'))) ∧ sr.SDead t q ∧
                          simp_step q s t" for t
  define EI where "EI c t ⟷ (∃M. sr.simp_rep t q (ss' M) ∧ simp_step q s t ∧
       heap_MsCRefVec_C t (secl q) = ?w ∧ length M = ?n ∧ unat c ≤ length ?E ∧
       ext_cur ?E (unat c) M = ext ?E ?M0 ∧ (ewf ?n ?E ⟶ ewf ?n (take (unat c) ?E)))" for c :: "64 word" and t
  have fail: "solver_fail' (bp q) ∙ t ⦃Q⦄"
    if "sr.simp_rep t q (ss' M)" "simp_step q s t" "¬ ewf ?n ?E" "⋀t'. EF t' ⟹ Q (Result 0) t'" for t M Q
    apply (rule runs_to_weaken[OF solver_fail'_sfailed[OF that(1)]])
    using that simp_step_trans unfolding sfailed_def EF_def by blast
  have ss0: "ss' ?M0 = ss" by (simp add: ss'_def)
  have ecl_len: "unat (MsCRefVec_C.size_C ?w) = length ?E"
    using cref.rep_len[OF sr.simp_rep_ecl[OF r]] by simp
  show ?thesis
    unfolding ms_simp_extend_model'_def
    apply runs_to_vcg
    subgoal using sr.simp_rep_valid[OF r] .
    subgoal using simp_bp_valid[OF sr.simp_rep_valid[OF r]] .
    subgoal using simp_rep_failed[OF r] by simp
    subgoal using simp_rep_failed[OF r] by simp
    subgoal using simp_rep_failed[OF r] by simp
    subgoal premises P
      apply (rule runs_to_whileLoop[where R="measure (λ(c, t). unat c)" and
          I="λr t. (∃c. r = Result c ∧ EI c t) ∨ (r = Exn 0 ∧ EF t)"])
      subgoal by simp
      subgoal
        apply (rule disjI1, rule exI, rule conjI[OF refl])
        unfolding EI_def using r ss0 ecl_len by (intro exI[of _ ?M0]) (simp add: ext_def)
      subgoal premises X for c t
      proof -
        have c0: "c = 0" using X(1) by (simp add: word_gt_0)
        obtain M where I: "sr.simp_rep t q (ss' M)" "simp_step q s t"
            "ext_cur ?E (unat c) M = ext ?E ?M0"
          using X(2) by (auto simp: EI_def)
        have "M = ext ?E ?M0" using I(3) c0 by (simp add: ext_cur.simps)
        then show ?thesis using I P simp_rep_failed[OF r] by runs_to_vcg (simp add: ss'_def)
      qed
      subgoal for e t
        using simp_rep_failed[OF r] P by (auto simp: EF_def ss'_def Result_eq_Exception)
      subgoal premises X for c t
      proof -
        obtain M where I: "sr.simp_rep t q (ss' M)" "simp_step q s t" "heap_MsCRefVec_C t (secl q) = ?w"
            "length M = ?n" "unat c ≤ length ?E" "ext_cur ?E (unat c) M = ext ?E ?M0"
            "ewf ?n ?E ⟶ ewf ?n (take (unat c) ?E)"
          using X(2) by (auto simp: EI_def)
        have c0: "0 < unat c" using X(1) by (simp add: unat_gt_0)
        note rt = I(1)
        have rb: "solver_rep t (bp q) ((sb ss)⦇model := M⦈)" using sr.simp_rep_base[OF rt] by (simp add: ss'_def)
        have et: "cref.rep t (secl q) ?E" using sr.simp_rep_ecl[OF rt] by (simp add: ss'_def)
        have ecell: "IS_VALID(32 word) t (MsCRefVec_C.data_C ?w +⇩p int i) ∧
                     heap_w32 t (MsCRefVec_C.data_C ?w +⇩p int i) = ?E ! i" if "i < length ?E" for i
          using cref.rep_cell_valid[OF et, of i] cref.rep_cap[OF et] cref.rep_cell_val[OF et that] that I(3)
          by simp
        note mr = solver_rep_ivec_rep[OF rb, of IModel]
        have mlen: "unat (MsIntVec_C.size_C (heap_MsIntVec_C t (ivp (bp q) IModel))) = length M"
          using int.rep_len[OF mr[THEN conjunct1]] by simp
        have mcell: "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p int k)) ∧
                     heap_w32 t (PTR_COERCE(32 signed word → 32 word)
                        (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p int k)) = word_of_int (M ! k)"
          if "k < length M" for k
          using int.rep_cell_valid[OF mr[THEN conjunct1], of k] int.rep_cap[OF mr[THEN conjunct1]]
                int.rep_cell_val[OF mr[THEN conjunct1], of k] that by simp
        have failt: "solver_fail' (bp q) ∙ u ⦃Q⦄"
          if "u = t" "¬ ewf ?n ?E" "⋀t'. EF t' ⟹ Q (Result 0) t'" for Q u
          unfolding that(1) by (rule fail[OF rt I(2) that(2)]) (rule that(3))
        define cc where "cc = unat c"
        define L where "L = ?E ! (cc - 1)"
        define k where "k = unat L"
        have cle: "cc ≤ length ?E" and cc0: "0 < cc" using I(5) c0 by (simp_all add: cc_def)
        have cn: "c ≠ 0" using X(1) by simp
        have c1: "unat (c - 1) = cc - 1" by (simp add: cc_def unat_minus_one[OF cn])
        have uc1: "uint (c - 1) = int (cc - 1)" using c1 by (simp add: uint_nat)
        have hL: "IS_VALID(32 word) t (MsCRefVec_C.data_C ?w +⇩p uint (c - 1)) ∧
                  heap_w32 t (MsCRefVec_C.data_C ?w +⇩p uint (c - 1)) = L"
          using ecell[of "cc - 1"] cle cc0 by (simp add: uc1 L_def)
        have uL: "unat (UCAST(32 → 64) L) = k" by (simp add: k_def unat_ucast_up_simp)
        have z: "(UCAST(32 → 64) L = 0) ⟷ k = 0" using uL by (metis unat_eq_zero)
        have lt: "(c - 1 < UCAST(32 → 64) L) ⟷ cc - 1 < k" using uL c1 by (simp add: word_less_nat_alt)
        have ewfc: "0 < k ∧ k ≤ cc - 1 ∧ ewf ?n (take (cc - 1 - k) ?E) ∧
                    (∀i. cc - 1 - k ≤ i ⟶ i < cc - 1 ⟶ (∃l. ?E ! i = word_of_int l ∧ wlit l ∧ lit_var l < ?n))"
          if e: "ewf ?n ?E"
        proof -
          have e': "ewf ?n (take cc ?E)" using I(7) e by (simp add: cc_def)
          have ne: "take cc ?E ≠ []" using cle cc0 by (cases ?E) auto
          have lt: "length (take cc ?E) = cc" using cle by simp
          have L': "take cc ?E ! (length (take cc ?E) - 1) = L" using lt cc0 by (simp add: L_def)
          note el = ewf_last[OF e' ne, unfolded L' lt, folded k_def]
          have "take (cc - 1 - k) (take cc ?E) = take (cc - 1 - k) ?E" by simp
          then show ?thesis using el cc0 by (auto simp: k_def L_def min_def)
        qed
        define st where "st = c - 1 - UCAST(32 → 64) L"
        define IJ0 where "IJ0 i t' ⟷ t' = t ∧ cc - k ≤ unat i ∧ unat i ≤ cc - 1 ∧
           (∀j∈{unat i..<cc - 1}. lfalse M (?E ! j))" for i :: "64 word" and t'
        define IJK where "IJK e t' ⟷
           (e = Some (Inr (0::8 word)) ∧ t' = t ∧ ¬ (∀j∈{cc - k..<cc - 1}. lfalse M (?E ! j))) ∨
           (e = Some (Inl (0::8 word)) ∧ EF t')" for e t'
        have IJ0D: "sa = t ∧ cc - k ≤ unat b ∧ unat b ≤ cc - 1 ∧ (∀j∈{unat b..<cc - 1}. lfalse M (?E ! j))"
          if "IJ0 b sa" for b sa
          using that by (simp add: IJ0_def)
        have IJKR: "v = 0 ∧ sa = t ∧ ¬ (∀j∈{cc - k..<cc - 1}. lfalse M (?E ! j))" if "IJK (Some (Inr v)) sa" for v sa
          using that by (simp add: IJK_def)
        have IJKL: "v = 0 ∧ EF sa" if "IJK (Some (Inl v)) sa" for v sa
          using that by (simp add: IJK_def)
        define P where "P = ?E ! (cc - 1 - k)"
        have szle: "(MsIntVec_C.size_C (heap_MsIntVec_C t (ivp (bp q) IModel)) ≤ UCAST(32 → 64) (x div 2)) ⟷
                    length M ≤ unat (x div 2)" for x :: "32 word"
          using mlen by (simp add: word_le_nat_alt unat_ucast_up_simp)
        show ?thesis
        proof (cases "k = 0 ∨ cc - 1 < k")
          case True
          show ?thesis
            supply failt[runs_to_vcg]
            apply runs_to_vcg
            apply (simp_all only: hL[THEN conjunct2] z lt)
            using hL True ewfc by auto
        next
          case False
          then have ok: "k ≠ 0" "¬ cc - 1 < k" by auto
          have ust: "unat st = cc - 1 - k" and ust1: "unat (c - UCAST(32 → 64) L) = cc - k"
          proof -
            have "UCAST(32 → 64) L ≤ c - 1" using ok uL c1 by (simp add: word_le_nat_alt)
            then show "unat st = cc - 1 - k" using uL c1 by (simp add: st_def unat_sub)
            have "UCAST(32 → 64) L ≤ c" using ok uL cc0 by (simp add: word_le_nat_alt cc_def)
            then show "unat (c - UCAST(32 → 64) L) = cc - k" using uL by (simp add: unat_sub cc_def)
          qed
          have hS: "IS_VALID(32 word) t (MsCRefVec_C.data_C ?w +⇩p uint st) ∧
                    heap_w32 t (MsCRefVec_C.data_C ?w +⇩p uint st) = P"
            using ecell[of "cc - 1 - k"] cle cc0 ust by (simp add: uint_nat P_def)
          have pivw: "∃l. P = word_of_int l ∧ wlit l ∧ lit_var l < ?n" if "ewf ?n ?E"
            using ewfc[OF that] ok cc0 unfolding P_def by auto
          have big_ewf: "¬ ewf ?n ?E" if "0x7FFFFFFF < P"
            using pivw wlit_le that by blast
          have sz_ewf: "¬ ewf ?n ?E" if "length M ≤ unat (P div 2)"
            using pivw wlit_var that I(4) by fastforce
          have ib: "unat i = cc - k" if "¬ c - UCAST(32 → 64) L < i" "cc - k ≤ unat i" for i
            using that ust1 by (simp add: word_less_nat_alt)
          have stc: "unat st < unat c" using ust ok cc0 by (simp add: cc_def)
          have i0: "IJ0 (c - 1) t" using c1 ok by (simp add: IJ0_def)
          ― ‹the model unchanged (some literal not false)›
          have keep: "EI st t" if "¬ (∀j∈{cc - k..<cc - 1}. lfalse M (?E ! j))"
          proof -
            have "ext_cur ?E cc M = ext_cur ?E (cc - 1 - k) M"
              using ext_cur_step[of cc ?E M] cc0 ok that by (simp add: L_def k_def) blast
            then show ?thesis
              unfolding EI_def using I ust ewfc ok cle by (intro exI[of _ M]) (auto simp: cc_def)
          qed
          ― ‹the pivot write›
          have wr: "EI st (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint (P div 2)) := P && 1)) t)"
            if all: "∀j∈{cc - k..<cc - 1}. lfalse M (?E ! j)" and pl: "length M > unat (P div 2)"
          proof -
            let ?M' = "M[unat (P div 2) := uint (P AND 1)]"
            have kk: "0 ≤ uint (P div 2)" "nat (uint (P div 2)) < length (iget IModel ((sb ss)⦇model := M⦈))"
              using pl by (simp_all add: unat_eq_nat_uint[symmetric])
            note w = solver_rep_ivec_set[OF rb kk, where y = "P AND 1"]
            have nu: "nat (uint (P div 2)) = unat (P div 2)" by (rule unat_eq_nat_uint[symmetric])
            let ?t = "heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint (P div 2)) := P && 1)) t"
            have b': "solver_rep ?t (bp q) ((sb ss)⦇model := ?M'⦈)"
              using w[THEN conjunct2, THEN conjunct1] nu by (simp add: sint_and1 comp_def)
            have k2: "sr.simp_rep ?t q ((ss' M)⦇sb := (sb ss)⦇model := ?M'⦈⦈) ∧ simp_step q t ?t"
              by (rule simp_rep_sstep[OF rt conjunct2[OF conjunct2[OF w]] b']) (simp_all add: ssded_def ss'_def)
            have e1: "ext_cur ?E cc M = ext_cur ?E (cc - 1 - k) ?M'"
              using ext_cur_step[of cc ?E M] cc0 ok all by (simp add: L_def k_def P_def)
            show ?thesis
              unfolding EI_def
              apply (rule exI[of _ ?M'])
              using k2 simp_step_trans[OF I(2)] I(3,4,6) ust ewfc ok cle e1
              by (auto simp: ss'_def cc_def)
          qed
          have wr': "EI st (heap_w32_update (λh. h(PTR_COERCE(32 signed word → 32 word)
                  (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint (P div 2)) := P && 1)) t)"
            if "¬ c - UCAST(32 → 64) L < i" "cc - k ≤ unat i" "∀j∈{unat i..<cc - 1}. lfalse M (?E ! j)"
               "¬ length M ≤ unat (P div 2)" for i
            using wr[of] ib[OF that(1,2)] that(3,4) by simp
          have mc: "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint x))"
            if "¬ length M ≤ unat x" for x :: "32 word"
          proof -
            have kx: "unat x < length M" using that by simp
            show ?thesis by (subst uint_nat) (rule mcell[OF kx, THEN conjunct1])
          qed
          have hI: "IS_VALID(32 word) t (MsCRefVec_C.data_C ?w +⇩p uint (i - 1)) ∧
                    heap_w32 t (MsCRefVec_C.data_C ?w +⇩p uint (i - 1)) = ?E ! (unat i - 1) ∧
                    unat (i - 1) = unat i - 1 ∧ cc - k < unat i ∧ cc - 1 - k ≤ unat i - 1 ∧ unat i - 1 < cc - 1"
            if "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1" for i
          proof -
            have gt: "cc - k < unat i" using that(1) ust1 by (simp add: word_less_nat_alt)
            then have i0: "i ≠ 0" by auto
            have u: "unat (i - 1) = unat i - 1" by (simp add: unat_minus_one[OF i0])
            have lt: "unat i - 1 < length ?E" using that(2) cle gt by linarith
            have ui: "uint (i - 1) = int (unat i - 1)" by (metis u uint_nat)
            have "cc - 1 - k ≤ unat i - 1 ∧ unat i - 1 < cc - 1" using gt that(2) ok by linarith
            then show ?thesis using ecell[OF lt] u gt unfolding ui by blast
          qed
          have hIw: "heap_w32 t (MsCRefVec_C.data_C ?w +⇩p uint (i - 1)) = ?E ! (unat i - 1)"
            if "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1" for i
            using hI[OF that] by blast
          have wv: "∃l. ?E ! (unat i - 1) = word_of_int l ∧ wlit l ∧ lit_var l < ?n"
            if "ewf ?n ?E" "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1" for i
            using ewfc[OF that(1)] hI[OF that(2,3)] by blast
          have big_i: "¬ ewf ?n ?E" if p: "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1"
              "0x7FFFFFFF < ?E ! (unat i - 1)" for i
          proof
            assume e: "ewf ?n ?E"
            obtain l where "?E ! (unat i - 1) = word_of_int l" "wlit l" using wv[OF e p(1,2)] by blast
            then show False using wlit_le[of l] p(3) by simp
          qed
          have sz_i: "¬ ewf ?n ?E" if p: "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1"
              "length M ≤ unat (?E ! (unat i - 1) div 2)" for i
          proof
            assume e: "ewf ?n ?E"
            obtain l where "?E ! (unat i - 1) = word_of_int l" "wlit l" "lit_var l < ?n"
              using wv[OF e p(1,2)] by blast
            then show False using wlit_var[of l] p(3) I(4) by simp
          qed
          have mc2: "IS_VALID(32 word) t (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint (UCAST(32 → 64) x)))"
            if "¬ length M ≤ unat x" for x :: "32 word"
            using mc[OF that] by (simp only: uint_ucast64)
          have mv2: "heap_w32 t (PTR_COERCE(32 signed word → 32 word)
                      (MsIntVec_C.data_C (heap_MsIntVec_C t (ivp (bp q) IModel)) +⇩p uint (UCAST(32 → 64) x))) =
                     word_of_int (M ! unat x)"
            if "¬ length M ≤ unat x" for x :: "32 word"
          proof -
            have kx: "unat x < length M" using that by simp
            show ?thesis unfolding uint_ucast64 by (subst uint_nat) (rule mcell[OF kx, THEN conjunct2])
          qed
          have nxt: "IJ0 (i - 1) t" if "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1"
              "∀j∈{unat i..<cc - 1}. lfalse M (?E ! j)" "lfalse M (?E ! (unat i - 1))" for i
          proof -
            note h = hI[OF that(1,2)]
            have "{unat i - 1..<cc - 1} = insert (unat i - 1) {unat i..<cc - 1}" using h by auto
            moreover have "cc - k ≤ unat i - 1" using h by linarith
            ultimately show ?thesis using h that(3,4) by (simp add: IJ0_def)
          qed
          have stop: "IJK (Some (Inr 0)) t" if "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1"
              "¬ lfalse M (?E ! (unat i - 1))" for i
            using hI[OF that(1,2)] that(3) by (auto simp: IJK_def)
          have ijkl: "IJK (Some (Inl 0)) t'" if "EF t'" for t'
            using that by (simp add: IJK_def)
          have dec: "unat (i - 1) < unat i" if "c - UCAST(32 → 64) L < i" "unat i ≤ cc - 1" for i
            using hI[OF that] by simp
          have lf1: "(ms_lbool_equal' (ms_lbool_xor' (MsLbool_C (UCAST(32 → 8) (word_of_int (M ! unat (x div 2))))) 1)
                        (MsLbool_C 1) = 0) ⟷ ¬ lfalse M x" if "x AND 1 = 1" for x :: "32 word"
            using that by (simp add: ms_lbool_equal'_spec ms_lbool_xor'_spec lfalse_def ucast_woi_8)
          have lf0: "(ms_lbool_equal' (ms_lbool_xor' (MsLbool_C (UCAST(32 → 8) (word_of_int (M ! unat (x div 2))))) 0)
                        (MsLbool_C 1) = 0) ⟷ ¬ lfalse M x" if "x AND 1 = 0" for x :: "32 word"
            using that by (simp add: ms_lbool_equal'_spec ms_lbool_xor'_spec lfalse_def ucast_woi_8)
          show ?thesis
            supply failt[runs_to_vcg]
            supply runs_to_whileLoop_fst[where J = IJ0 and K = IJK and
                R = "measure (λ((a::8 word, i::64 word), t::lifted_globals). unat i)", runs_to_vcg]
            apply runs_to_vcg
            apply (simp_all (no_asm_use) only: hL[THEN conjunct2] z lt base_model_ptr ok simp_thms flip: st_def)
            apply (all ‹((drule IJ0D IJKR IJKL)+, elim conjE, hypsubst)?›)
            apply (simp_all (no_asm_use) only: hS[THEN conjunct2] szle simp_thms zero_neq_one one_neq_zero)
            apply (all ‹(solves ‹rule hL[THEN conjunct1] hS[THEN conjunct1] i0 stc›)?›)
            apply (all ‹(solves ‹rule big_ewf sz_ewf keep mc wr' ijkl, assumption+›)?›)
            apply (simp_all only: hIw mv2 lf1 lf0 simp_thms)
            apply (all ‹(solves ‹rule conjunct1[OF hI] big_i sz_i mc2 stop nxt dec, assumption+›)?›)
            done
        qed
      qed
      done
    done
qed

end
