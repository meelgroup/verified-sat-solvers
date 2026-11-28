(* SIMP_PLAN WP4b (SAssign): the assignment-level steps of Assign_Steps.thy
   and Maintain_Steps.thy (enqueue, new decision level, cancel, set decision
   variable, polarity/activity/heap frame steps, rebuild of the order heap)
   preserve the simp-phase invariant swf H R X Z (theories/Simp_State.thy).
   These are the "(b) easy" entries of isabelle/WP4_AUDIT.md.

   Method.  The heap-theory proofs of enq_wf, new_level_wf, cancel_wf_gen and
   set_dec_wf use W5 and W11 only through W5_cong/W11_cong and (enq_wf) the
   aliveness of a database reason.  swf states W4, W6, W7 and W10 over the
   view SD R cs (Simp_State.drop_refs), and these steps do not touch
   ar/cls/lrn/nv/wl/hooks, so they commute with SD R.  We therefore
   - define wfc = solver_wf without W5 and W11 (wfc7: also without W7);
   - show swf H R X Z cs <-> wfc (SD R cs) /\ SW5 /\ SWX /\ SW11 (swf_wfc)
     and the transfer lemma swf_transfer (SW5/SWX/SW11 depend only on
     ar/cls/lrn/nv/wl/hooks);
   - copy the four proofs with solver_wf replaced by wfc (<name>_wfc; the
     text is the heap-theory proof with the w5/w11 lines removed and, in
     enq, W5_alive replaced by the premise al); line references are given
     before each copy;
   - conclude <name>_swf through SD R (f cs) = f (SD R cs) (SD_comm).
   The heap-level specs of these functions have only local preconditions
   (class (a)) and are not restated here. *)
theory SAssign
  imports SBCP "MiniSat_AC2.Assign4" "MiniSat_AC2.Maintain3"
begin

section ‹‹swf› through the compacted view›

definition wfc :: "cst ⇒ bool" where
  "wfc cs ⟷ W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 cs ∧ W6 cs ∧ W7 cs ∧ W8 cs ∧ W9 cs ∧ W10 cs"

definition wfc7 :: "cst ⇒ bool" where
  "wfc7 cs ⟷ W0 cs ∧ W1 cs ∧ W2 cs ∧ W3 cs ∧ W4 cs ∧ W6 cs ∧ W8 cs ∧ W9 cs ∧ W10 cs"

text ‹Numbered like ‹solver_wfD›, with ‹True› in the places of W5 and W11.›
lemma wfcD:
  assumes "wfc cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "True" "W6 cs" "W7 cs" "W8 cs" "W9 cs" "W10 cs" "True"
  using assms by (simp_all add: wfc_def)

lemma wfc_wfc7: "wfc cs ⟷ wfc7 cs ∧ W7 cs"
  by (auto simp: wfc_def wfc7_def)

lemma SD_sel [simp]:
  "failed (SD R cs) = failed cs" "seen (SD R cs) = seen cs" "tcap (SD R cs) = tcap cs"
  "pol (SD R cs) = pol cs" "act (SD R cs) = act cs" "hix (SD R cs) = hix cs" "hp (SD R cs) = hp cs"
  "asm (SD R cs) = asm cs" "cfg (SD R cs) = cfg cs"
  by (simp_all add: Simp_State.drop_refs_def)

lemma SD_derived [simp]:
  "dl (SD R cs) = dl cs" "lv (SD R cs) = lv cs" "level_at (SD R cs) = level_at cs" "tlast (SD R cs) = tlast cs"
  by (simp_all add: dl_def lv_def level_at_def tlast_def fun_eq_iff)

lemma swf_wfc:
  "swf H R X Z cs ⟷ wfc (SD R cs) ∧ SW5 R X Z cs ∧ SWX (X ∪ Z) cs ∧ SW11 H cs"
proof -
  have e: "W0 (SD R cs) = W0 cs" "W1 (SD R cs) = W1 cs" "W2 (SD R cs) = W2 cs" "W3 (SD R cs) = W3 cs"
    "W8 (SD R cs) = W8 cs" "W9 (SD R cs) = W9 cs"
    by (rule W0_cong W1_cong W2_cong W3_cong W8_cong bcp_W9_cong; simp)+
  show ?thesis unfolding swf_def wfc_def e by blast
qed

lemma swf_wfcD: "swf H R X Z cs ⟹ wfc (SD R cs)"
  by (simp add: swf_wfc)

lemma swf_alive_SD: "swf H R X Z cs ⟹ r ∈ db_refs (SD R cs) ⟹ alive (ar cs) r"
  using swfD(6) unfolding SW5_def by blast

lemma swf_transfer:
  assumes w: "swf H R X Z cs" and c: "wfc (SD R cs')"
    and e: "ar cs' = ar cs" "cls cs' = cls cs" "lrn cs' = lrn cs" "nv cs' = nv cs"
      "cst.wl cs' = cst.wl cs" "hooks cs' = hooks cs"
  shows "swf H R X Z cs'"
proof -
  have a: "clits cs' = clits cs" "cl cs' = cl cs" "db_refs cs' = db_refs cs"
      "db_refs (SD R cs') = db_refs (SD R cs)"
    using e by (simp_all add: clits_def cl_def db_refs_def db_refs_drop fun_eq_iff)
  have "SW5 R X Z cs' = SW5 R X Z cs" by (simp only: SW5_def e a)
  moreover have "SWX (X ∪ Z) cs' = SWX (X ∪ Z) cs" by (simp only: SWX_def e)
  moreover have "SW11 H cs' = SW11 H cs" by (simp only: SW11_def e)
  ultimately show ?thesis using w c by (simp add: swf_wfc)
qed

lemma SD_comm:
  "SD R (enq cs l r) = enq (SD R cs) l r"
  "SD R (new_level cs) = new_level (SD R cs)"
  "SD R (cancel cs lev H IX) = cancel (SD R cs) lev H IX"
  "SD R (set_dec cs v e H IX) = set_dec (SD R cs) v e H IX"
  "SD R (rebuild_eff cs H IX) = rebuild_eff (SD R cs) H IX"
  "SD R (set_pol cs v s) = set_pol (SD R cs) v s"
  "SD R (decay cs vi) = decay (SD R cs) vi"
  "SD R (bump cs A vi H IX) = bump (SD R cs) A vi H IX"
  by (simp_all add: Simp_State.drop_refs_def enq_def new_level_def cancel_def cancel_ass_def
      cancel_pol_def set_dec_def rebuild_eff_def set_pol_def decay_def bump_def dl_def cong: if_cong)

section ‹Frame steps›

text ‹Copy of ‹wf_frame› (Assign_Steps.thy:1013) without W5 and W11.›
lemma wfc_frame:
  assumes wf: "wfc cs"
    and e: "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
      "dec cs' = dec cs" "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
      "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs" "tcap cs' = tcap cs"
      "dirties cs' = dirties cs" "cst.wl cs' = cst.wl cs" "ar cs' = ar cs" "cls cs' = cls cs"
      "lrn cs' = lrn cs" "hooks cs' = hooks cs"
      "length (pol cs') = length (pol cs)" "length (act cs') = length (act cs)"
      "length (hix cs') = length (hix cs)"
      "dec_vars (ctr cs') = dec_vars (ctr cs)" "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
      "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
    and w8: "W8 cs'"
  shows "wfc cs'"
proof -
  have a: "dl cs' = dl cs" "level_at cs' = level_at cs" "lv cs' = lv cs" "tlast cs' = tlast cs"
    "clits cs' = clits cs" "db_refs cs' = db_refs cs" "cl cs' = cl cs"
    using e by (simp_all add: dl_def level_at_def lv_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have "W0 cs' = W0 cs" by (simp only: W0_def e a)
  moreover have "W1 cs' = W1 cs" by (simp only: W1_def e a)
  moreover have "W2 cs' = W2 cs" by (simp only: W2_def e a)
  moreover have "W3 cs' = W3 cs" by (simp only: W3_def e a)
  moreover have "W4 cs' = W4 cs" by (simp only: W4_def e a)
  moreover have "W6 cs' = W6 cs" by (simp only: W6_def e a)
  moreover have "W7 cs' = W7 cs" by (simp only: W7_def wl_inv_def e a)
  moreover have "W9 cs' = W9 cs" by (simp only: W9_def e a)
  moreover have "W10 cs' = W10 cs" by (simp only: W10_def e a)
  ultimately show ?thesis using w8 wf by (simp add: wfc_def)
qed

lemma swf_frame:
  assumes w: "swf H R X Z cs"
    and e: "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
      "dec cs' = dec cs" "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
      "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs" "tcap cs' = tcap cs"
      "dirties cs' = dirties cs" "cst.wl cs' = cst.wl cs" "ar cs' = ar cs" "cls cs' = cls cs"
      "lrn cs' = lrn cs" "hooks cs' = hooks cs"
      "length (pol cs') = length (pol cs)" "length (act cs') = length (act cs)"
      "length (hix cs') = length (hix cs)"
      "dec_vars (ctr cs') = dec_vars (ctr cs)" "clauses_literals (ctr cs') = clauses_literals (ctr cs)"
      "learnts_literals (ctr cs') = learnts_literals (ctr cs)"
    and w8: "W8 cs'"
  shows "swf H R X Z cs'"
proof (rule swf_transfer[OF w _ e(15,16,17,3,14,18)])
  have w8': "W8 (SD R cs')" using w8 W8_cong[of "SD R cs'" cs'] by simp
  show "wfc (SD R cs')"
    by (rule wfc_frame[OF swf_wfcD[OF w] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w8'])
       (simp_all add: e)
qed

text ‹Copy of ‹wf_heap_swap› (Assign_Steps.thy:1046).›
lemma swf_heap_swap:
  assumes "swf H0 R X Z cs" "heap_keys_ok H IX" "length IX = length (hix cs)"
    and "∀u<nv cs. ass cs ! u = 2 ∧ dec cs ! u = 1 ⟶ int u ∈ set H"
  shows "swf H0 R X Z (cs⦇hp := H, hix := IX⦈)"
proof (rule swf_frame[OF assms(1)])
  show "W8 (cs⦇hp := H, hix := IX⦈)"
    using swfD(1)[OF assms(1)] assms(2-4) by (simp add: W8_def W0_def)
qed (simp_all add: assms(3))

theorem set_pol_swf: "swf H R X Z cs ⟹ swf H R X Z (set_pol cs v s)"
  by (rule swf_frame) (use swfD(10)[of H R X Z cs] in ‹simp_all add: set_pol_def W8_def›)

theorem decay_swf: "swf H R X Z cs ⟹ swf H R X Z (decay cs vi)"
  by (rule swf_frame) (use swfD(10)[of H R X Z cs] in ‹simp_all add: decay_def W8_def›)

text ‹As ‹bump_wf› (Assign_Steps.thy:1114).›
theorem bump_swf:
  assumes w: "swf H0 R X Z cs" and b: "bump_ok cs A H IX"
  shows "swf H0 R X Z (bump cs A vi H IX)"
proof -
  let ?X = "cs⦇act := A, cfg := (cfg cs)⦇var_inc := vi⦈⦈"
  have x: "swf H0 R X Z ?X"
    by (rule swf_frame[OF w]) (use swfD(10)[OF w] b in ‹simp_all add: W8_def bump_ok_def›)
  have "swf H0 R X Z (?X⦇hp := H, hix := IX⦈)"
  proof (rule swf_heap_swap[OF x])
    show "heap_keys_ok H IX" "length IX = length (hix ?X)" using b by (simp_all add: bump_ok_def)
    show "∀u<nv ?X. ass ?X ! u = 2 ∧ dec ?X ! u = 1 ⟶ int u ∈ set H"
      using swfD(10)[OF w] b by (simp add: W8_def bump_ok_def)
  qed
  then show ?thesis by (simp add: bump_def)
qed

text ‹As ‹rebuild_wf› (Maintain_Steps.thy:859).›
theorem rebuild_swf:
  assumes w: "swf H0 R X Z cs" and ok: "rebuild_ok cs H IX"
  shows "swf H0 R X Z (rebuild_eff cs H IX)"
  unfolding rebuild_eff_def
  using ok by (intro swf_heap_swap[OF w]) (auto simp: rebuild_ok_def)

section ‹Set decision variable›

text ‹Copy of ‹wf_frame_dec› (Assign_Steps.thy:1159) without W5 and W11.›
lemma wfc_frame_dec:
  assumes wf: "wfc cs"
    and e: "ok cs' = ok cs" "failed cs' = failed cs" "nv cs' = nv cs" "ass cs' = ass cs"
      "seen cs' = seen cs" "lvl cs' = lvl cs" "rsn cs' = rsn cs"
      "trail cs' = trail cs" "tlim cs' = tlim cs" "qh cs' = qh cs"
      "dirties cs' = dirties cs" "cst.wl cs' = cst.wl cs" "ar cs' = ar cs" "cls cs' = cls cs"
      "lrn cs' = lrn cs" "hooks cs' = hooks cs"
    and w: "W0 cs'" "W8 cs'" "W10 cs'"
  shows "wfc cs'"
proof -
  have a: "dl cs' = dl cs" "level_at cs' = level_at cs" "lv cs' = lv cs" "tlast cs' = tlast cs"
    "clits cs' = clits cs" "db_refs cs' = db_refs cs" "cl cs' = cl cs"
    using e by (simp_all add: dl_def level_at_def lv_def tlast_def clits_def cl_def db_refs_def fun_eq_iff)
  have "W1 cs' = W1 cs" by (simp only: W1_def e a)
  moreover have "W2 cs' = W2 cs" by (simp only: W2_def e a)
  moreover have "W3 cs' = W3 cs" by (simp only: W3_def e a)
  moreover have "W4 cs' = W4 cs" by (simp only: W4_def e a)
  moreover have "W6 cs' = W6 cs" by (simp only: W6_def e a)
  moreover have "W7 cs' = W7 cs" by (simp only: W7_def wl_inv_def e a)
  moreover have "W9 cs' = W9 cs" by (simp only: W9_def e a)
  ultimately show ?thesis using w wf by (simp add: wfc_def)
qed

text ‹Copy of ‹set_dec_wf› (Assign_Steps.thy:1184).›
lemma set_dec_wfc:
  assumes wf: "wfc cs" and v: "v < nv cs" and h: "set_dec_heap cs v e H IX"
  shows "wfc (set_dec cs v e H IX)"
proof (rule wfc_frame_dec[OF wf])
  note W = wfcD[OF wf]
  let ?c = "set_dec cs v e H IX"
  have lens: "length (dec cs) = nv cs" "length (hix cs) = nv cs" using W(1) by (simp_all add: W0_def)
  show "W0 ?c" using W(1) h v by (auto simp: W0_def set_dec_def set_dec_heap_def nth_list_update dl_def)
  show "W8 ?c"
    unfolding W8_def
  proof (intro conjI allI impI)
    show "length (hix ?c) = nv ?c" "heap_keys_ok (hp ?c) (hix ?c)"
      using h lens by (simp_all add: set_dec_def set_dec_heap_def)
  next
    fix u assume u: "u < nv ?c" "ass ?c ! u = 2 ∧ dec ?c ! u = 1"
    show "int u ∈ set (hp ?c)"
    proof (cases "u = v")
      case True
      then show ?thesis using u h lens by (auto simp: set_dec_def set_dec_heap_def split: if_splits)
    next
      case False
      then have "int u ∈ set (hp cs)" using u W(9) by (simp add: set_dec_def W8_def)
      then show ?thesis using h by (auto simp: set_dec_def set_dec_heap_def split: if_splits)
    qed
  qed
  show "W10 ?c"
  proof -
    let ?S = "{u. u < nv cs ∧ dec cs ! u = 1}"
    have S': "{u. u < nv cs ∧ (dec cs)[v := (if e then 1 else 0)] ! u = 1} =
              (if e then insert v ?S else ?S - {v})"
      using v lens by (auto simp: nth_list_update)
    have d01: "dec cs ! v = 0 ∨ dec cs ! v = 1" using W(1) v by (simp add: W0_def)
    have fin: "finite ?S" by simp
    have dv: "dec_vars (ctr cs) = of_nat (card ?S)" using W(11) by (simp add: W10_def)
    have "dec_vars (ctr ?c) = of_nat (card {u. u < nv ?c ∧ dec ?c ! u = 1})"
    proof (cases e)
      case True
      show ?thesis
      proof (cases "dec cs ! v = 0")
        case True
        then have "v ∉ ?S" by simp
        then show ?thesis using ‹e› True dv S' fin by (simp add: set_dec_def)
      next
        case False
        then have "v ∈ ?S" using d01 v by simp
        then show ?thesis using ‹e› False dv S' by (simp add: set_dec_def insert_absorb)
      qed
    next
      case False
      show ?thesis
      proof (cases "dec cs ! v = 0")
        case True
        then have "v ∉ ?S" by simp
        then show ?thesis using ‹¬ e› True dv S' by (simp add: set_dec_def)
      next
        case dv1: False
        then have vin: "v ∈ ?S" using d01 v by simp
        have c: "card (?S - {v}) = card ?S - 1" "1 ≤ card ?S"
          using card_Diff_singleton[OF vin] card_gt_0_iff[of ?S] fin vin by auto
        have "(of_nat (card ?S - 1) :: 64 word) = of_nat (card ?S) - 1"
          using c(2) by simp
        then show ?thesis using ‹¬ e› dv1 dv S' c(1) by (simp add: set_dec_def)
      qed
    qed
    then show ?thesis using W(11) by (simp add: W10_def set_dec_def clits_def cl_def)
  qed
qed (simp_all add: set_dec_def)

theorem set_dec_swf:
  assumes w: "swf H0 R X Z cs" and v: "v < nv cs" and h: "set_dec_heap cs v e H IX"
  shows "swf H0 R X Z (set_dec cs v e H IX)"
proof (rule swf_transfer[OF w])
  have h': "set_dec_heap (SD R cs) v e H IX" using h by (simp add: set_dec_heap_def)
  show "wfc (SD R (set_dec cs v e H IX))"
    unfolding SD_comm by (rule set_dec_wfc[OF swf_wfcD[OF w] _ h']) (use v in simp)
qed (simp_all add: set_dec_def)

section ‹New decision level›

text ‹Copy of ‹new_level_wf› (Assign_Steps.thy:466).›
lemma new_level_wfc:
  assumes wf: "wfc cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
  shows "wfc (new_level cs)"
proof -
  note W = wfcD[OF wf]
  let ?c = "new_level cs" and ?M = "trail cs"
  have lvle: "lv cs (lit_var (?M ! i)) ≤ dl cs" if "i < length ?M" for i
    using lv_trail[OF W(3) that] level_at_le_dl by simp
  have w0: "W0 ?c" using W(1) d by (simp add: W0_def new_level_def dl_def)
  have w1: "W1 ?c" using W(2) by (simp add: W1_def new_level_def)
  have w2: "W2 ?c" by (rule new_level_W2[OF W(3)])
  have w3: "W3 ?c" using W(4) q by (simp add: W3_def tlast_def new_level_def)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have i': "i < length ?M" by (simp add: new_level_def)
    have "W4_at cs i" using W(5) i' by (simp add: W4_alt)
    moreover have "lv ?c = lv cs" by (simp add: new_level_def lv_def fun_eq_iff)
    moreover have "0 < lv cs (lit_var (?M ! i)) ⟹
        tlim ?c ! (lv cs (lit_var (?M ! i)) - 1) = tlim cs ! (lv cs (lit_var (?M ! i)) - 1)"
    proof -
      assume "0 < lv cs (lit_var (?M ! i))"
      then have "lv cs (lit_var (?M ! i)) - 1 < dl cs" using lvle[OF i'] by linarith
      then show ?thesis by (simp add: new_level_def nth_append dl_def)
    qed
    ultimately show "W4_at ?c i"
      by (simp add: W4_at_def new_level_def db_refs_def clits_def cl_def)
  qed
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7) new_level_def)
  have w7: "W7 ?c" using W(8) by (simp add: W7_def new_level_wl_inv) (simp add: new_level_def)
  have w8: "W8 ?c" using W(9) by (simp add: W8_def new_level_def)
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10) new_level_def)
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(11) new_level_def)
  show ?thesis using w0 w1 w2 w3 w4 w6 w7 w8 w9 w10 by (simp add: wfc_def)
qed

theorem new_level_swf:
  assumes w: "swf H R X Z cs" and q: "qh cs = length (trail cs)" and d: "dl cs < ms_int_max - 1"
  shows "swf H R X Z (new_level cs)"
proof (rule swf_transfer[OF w])
  show "wfc (SD R (new_level cs))"
    unfolding SD_comm by (rule new_level_wfc[OF swf_wfcD[OF w]]) (use q d in simp_all)
qed (simp_all add: new_level_def)

section ‹Enqueue›

text ‹Copy of ‹enq_wf› (Assign_Steps.thy:188); the aliveness of a database
  reason (‹W5_alive›) is the premise ‹al›.›
lemma enq_wfc:
  assumes wf: "wfc cs" and al: "⋀r. r ∈ db_refs cs ⟹ alive (ar cs) r" and pre: "enq_pre cs l" and rs: "reason_ok cs l r"
  shows "wfc (enq cs l r)"
proof -
  note W = wfcD[OF wf]
  let ?v = "lit_var l" and ?M = "trail cs" and ?c = "enq cs l r"
  have vl: "valid_lit (nv cs) l" and un: "¬ assigned cs ?v" using pre by (simp_all add: enq_pre_def)
  have v_lt: "?v < nv cs" using vl by (simp add: valid_lit_def)
  have notin: "?v ∉ lit_var ` set ?M" by (rule W1_unassigned_not_in_trail[OF W(2) un])
  have ne: "lit_var x ≠ ?v" "?v ≠ lit_var x" if "x ∈ set ?M" for x using notin that by (metis image_eqI)+
  have len: "length (ass cs) = nv cs" "length (rsn cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have lv_old: "lv ?c (lit_var x) = lv cs (lit_var x)" if "x ∈ set ?M" for x
    using ne[OF that] by (simp add: lv_def)
  have lv_new: "lv ?c ?v = dl cs" using v_lt len by (simp add: lv_def)
  have w0: "W0 ?c" using W(1) v_lt by (auto simp: W0_def dl_def nth_list_update)
  have w1: "W1 ?c"
    using W(2) notin vl valid_lit_ok[OF vl] ne len v_lt
    by (auto simp: W1_def trail_consistent_def nth_list_update lit_ok_def)
  have w2: "W2 ?c"
    unfolding W2_def
  proof (intro conjI)
    show "sorted (map nat (tlim ?c))" using W(3) by (simp add: W2_def)
  next
    show "∀k<dl ?c. 0 ≤ tlim ?c ! k ∧ nat (tlim ?c ! k) ≤ length (trail ?c)"
      using W(3) by (fastforce simp: W2_def)
  next
    show "∀i<length (trail ?c). lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
    proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    show "lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
    proof (cases "i < length ?M")
      case True
      then have "?M ! i ∈ set ?M" by simp
      then show ?thesis using True W(3) ne by (simp add: nth_append W2_def)
    next
      case False
      then have "i = length ?M" using i by simp
      then show ?thesis using v_lt len level_at_full[OF W(3)] by simp
    qed
    qed
  qed
  have w3: "W3 ?c" using W(4) by (auto simp: W3_def tlast_def split: if_splits)
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    show "W4_at ?c i"
    proof (cases "i < length ?M")
      case True
      then have m: "?M ! i ∈ set ?M" by simp
      have "W4_at cs i" using W(5) True by (simp add: W4_alt)
      then show ?thesis using True ne[OF m] lv_old[OF m] by (simp add: W4_at_def nth_append)
    next
      case False
      then have ii: "i = length ?M" using i by simp
      have t: "trail ?c ! i = l" using ii by simp
      have rv: "rsn ?c ! ?v = r" using v_lt len by simp
      show ?thesis unfolding W4_at_def t rv lv_new
        using rs ii al by (auto simp: reason_ok_def last_conv_nth dl_def)
    qed
  qed
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7))
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def
  proof (intro impI ballI allI)
    fix r' k assume okc: "ok ?c" and r': "r' ∈ db_refs ?c" and k: "k < 2"
      and p: "lit_neg (clits ?c r' ! k) ∈ set (take (qh ?c) (trail ?c))"
    have "qh cs ≤ length ?M" using W(4) by (simp add: W3_def)
    then have p': "lit_neg (clits cs r' ! k) ∈ set (take (qh cs) ?M)" using p by simp
    obtain K where K: "K ∈ set (clits cs r')" "K ∈ set ?M"
      "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r' ! k))"
      using W(8) okc r' k p' unfolding W7_def wl_inv_def by auto
    have "lit_neg (clits cs r' ! k) ∈ set ?M" using p' by (meson in_set_takeD)
    from lv_old[OF this] have "lv ?c (lit_var (clits cs r' ! k)) = lv cs (lit_var (clits cs r' ! k))"
      by simp
    then show "∃K∈set (clits ?c r'). K ∈ set (trail ?c) ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits ?c r' ! k))"
      using K lv_old[OF K(2)] by auto
  qed
  have w8: "W8 ?c" using W(9) len v_lt by (auto simp: W8_def nth_list_update)
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10))
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(11))
  show ?thesis using w0 w1 w2 w3 w4 w6 w7 w8 w9 w10 by (simp add: wfc_def)
qed

text ‹The reason is a clause of the compacted view (not lazily removed).›
theorem enq_swf:
  assumes w: "swf H R X Z cs" and pre: "enq_pre cs l" and rs: "reason_ok (SD R cs) l r"
  shows "swf H R X Z (enq cs l r)"
proof (rule swf_transfer[OF w])
  have al: "alive (ar (SD R cs)) r'" if "r' ∈ db_refs (SD R cs)" for r'
    using swf_alive_SD[OF w that] by simp
  have pre': "enq_pre (SD R cs) l" using pre by (simp add: enq_pre_def assigned_def)
  show "wfc (SD R (enq cs l r))"
    unfolding SD_comm by (rule enq_wfc[OF swf_wfcD[OF w] al pre' rs])
qed simp_all

section ‹Cancel›

text ‹Copy of ‹cancel_wf_gen› (Assign_Steps.thy:730) under ‹wfc7›.›
lemma cancel_wfc_gen:
  assumes wf: "wfc7 cs" and lev: "lev < dl cs"
    and wq: "ok cs ⟹ wl_inv Q cs" and bq: "nat (tlim cs ! lev) ≤ Q"
    and hp: "cancel_heap cs lev H IX"
  shows "wfc (cancel cs lev H IX)"
proof -
  have W: "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "True" "W6 cs" "W8 cs" "W9 cs" "W10 cs" "True"
    using wf by (simp_all add: wfc7_def)
  let ?b = "nat (tlim cs ! lev)" and ?M = "trail cs" and ?c = "cancel cs lev H IX"
  let ?D = "(λi. lit_var (trail cs ! i)) ` {?b..<length ?M}"
  have bM: "?b ≤ length ?M" using W2_tlim_le[OF W(3) lev] .
  have f: "trail ?c = take ?b ?M" "tlim ?c = take lev (tlim cs)" "qh ?c = ?b"
    "ass ?c = cancel_ass cs ?b" "pol ?c = cancel_pol cs ?b" "hp ?c = H" "hix ?c = IX"
    "nv ?c = nv cs" "failed ?c = failed cs" "ok ?c = ok cs" "rsn ?c = rsn cs" "lvl ?c = lvl cs"
    "dec ?c = dec cs" "seen ?c = seen cs" "act ?c = act cs" "cst.wl ?c = cst.wl cs" "ar ?c = ar cs"
    "cls ?c = cls cs" "lrn ?c = lrn cs" "dirties ?c = dirties cs" "tcap ?c = tcap cs"
    "ctr ?c = ctr cs" "hooks ?c = hooks cs" "asm ?c = asm cs"
    using lev by (simp_all add: cancel_def)
  have dlc: "dl ?c = lev" using f lev by (simp add: dl_def)
  have lens: "length (ass cs) = nv cs" "length (pol cs) = nv cs" "length (lvl cs) = nv cs"
    using W(1) by (simp_all add: W0_def)
  have dist: "distinct (map lit_var ?M)" by (rule W1_distinct[OF W(2)])
  have notD: "lit_var (?M ! i) ∉ ?D" if "i < ?b" for i
  proof
    assume "lit_var (?M ! i) ∈ ?D"
    then obtain j where "?b ≤ j" "j < length ?M" "lit_var (?M ! j) = lit_var (?M ! i)" by auto
    with distinct_map_nth_inj[OF dist, of j i] that bM show False by simp
  qed
  have vlt: "lit_var x < nv cs" if "x ∈ set ?M" for x using W1_valid[OF W(2) that] by (simp add: valid_lit_def)
  have ass_keep: "cancel_ass cs ?b ! lit_var (?M ! i) = ass cs ! lit_var (?M ! i)" if "i < ?b" for i
    using notD[OF that] vlt[of "?M ! i"] that bM lens by (simp add: nth_cancel_ass)
  have la: "level_at ?c i = level_at cs i" if "i < ?b" for i
  proof -
    have "{k. k < dl ?c ∧ nat (tlim ?c ! k) ≤ i} = {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}"
    proof (intro set_eqI iffI)
      fix k assume "k ∈ {k. k < dl ?c ∧ nat (tlim ?c ! k) ≤ i}"
      then show "k ∈ {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}" using dlc f lev by auto
    next
      fix k assume k: "k ∈ {k. k < dl cs ∧ nat (tlim cs ! k) ≤ i}"
      have "k < lev"
      proof (rule ccontr)
        assume "¬ k < lev"
        then have "?b ≤ nat (tlim cs ! k)" using W2_sorted_le[OF W(3)] k by simp
        then show False using k that by simp
      qed
      then show "k ∈ {k. k < dl ?c ∧ nat (tlim ?c ! k) ≤ i}" using k dlc f by auto
    qed
    then show ?thesis by (simp add: level_at_def)
  qed
  have lvc: "lv ?c = lv cs" using f by (simp add: lv_def fun_eq_iff)
  have lv_le: "lv cs (lit_var (?M ! i)) ≤ lev" if "i < ?b" for i
    using lv_trail[OF W(3), of i] below_boundary_iff[OF W(3) lev, of i] that bM by simp
  have w0: "W0 ?c" using W(1) f dlc lev hp
    by (auto simp: W0_def cancel_heap_def nth_cancel_ass)
  have w1: "W1 ?c"
    unfolding W1_def f
  proof (intro conjI ballI allI impI)
    show "trail_consistent (take ?b ?M)"
      using W1_trail_consistent[OF W(2)]
      by (auto simp: trail_consistent_def take_map[symmetric] dest: in_set_takeD)
  next
    fix l assume "l ∈ set (take ?b ?M)"
    then show "valid_lit (nv cs) l" using W1_valid[OF W(2)] by (auto dest: in_set_takeD)
  next
    fix l assume "l ∈ set (take ?b ?M)"
    then obtain i where i: "i < ?b" "l = ?M ! i" using bM by (auto simp: in_set_conv_nth)
    then show "cancel_ass cs ?b ! lit_var l = (if lit_sign l then 1 else 0)"
      using ass_keep[OF i(1)] W1_ass[OF W(2)] bM by simp
  next
    fix v assume v: "v < nv cs" "cancel_ass cs ?b ! v ≠ 2"
    then have "v ∉ ?D" "ass cs ! v ≠ 2" using lens by (simp_all add: nth_cancel_ass split: if_splits)
    moreover from this(2) obtain x where "x ∈ set ?M" "v = lit_var x"
      using W(2) v(1) by (auto simp: W1_def)
    then obtain i where "i < length ?M" "v = lit_var (?M ! i)" by (auto simp: in_set_conv_nth)
    ultimately show "v ∈ lit_var ` set (take ?b ?M)"
      by (metis atLeastLessThan_iff image_eqI not_le_imp_less in_set_conv_nth length_take
                min_absorb2 bM nth_take)
  qed
  have w2: "W2 ?c"
    unfolding W2_def
  proof (intro conjI)
    show "sorted (map nat (tlim ?c))"
      using W(3) f by (simp add: W2_def take_map[symmetric])
  next
    show "∀k<dl ?c. 0 ≤ tlim ?c ! k ∧ nat (tlim ?c ! k) ≤ length (trail ?c)"
      using W(3) f dlc lev bM W2_sorted_le[OF W(3), of _ lev] by (auto simp: W2_def)
  next
    show "∀i<length (trail ?c). lvl ?c ! lit_var (trail ?c ! i) = int (level_at ?c i)"
      using W(3) f la bM by (auto simp: W2_def)
  qed
  have w3: "W3 ?c"
  proof -
    have tl: "tlast ?c = (if lev = 0 then 0 else nat (last (take lev (tlim cs))))"
      using f lev by (auto simp: tlast_def dl_def)
    have "tlast ?c ≤ ?b"
    proof (cases "lev = 0")
      case False
      then have "last (take lev (tlim cs)) = tlim cs ! (lev - 1)"
        using lev by (subst last_conv_nth) (auto simp: dl_def min_def)
      then show ?thesis using tl False W2_sorted_le[OF W(3), of "lev - 1" lev] lev
        by simp
    qed (use tl in simp)
    then show ?thesis using f bM by (simp add: W3_def)
  qed
  have w4: "W4 ?c"
    unfolding W4_alt
  proof (intro allI impI)
    fix i assume i: "i < length (trail ?c)"
    then have ib: "i < ?b" using f by simp
    have "W4_at cs i" using W(5) ib bM by (simp add: W4_alt)
    moreover have "0 < lv cs (lit_var (?M ! i)) ⟹
        tlim ?c ! (lv cs (lit_var (?M ! i)) - 1) = tlim cs ! (lv cs (lit_var (?M ! i)) - 1)"
      using lv_le[OF ib] f by simp
    moreover have "take i (take ?b ?M) = take i ?M" using ib by (simp add: min_def)
    ultimately show "W4_at ?c i"
      using ib f lvc by (simp add: W4_at_def db_refs_def clits_def cl_def)
  qed
  have w6: "W6 ?c" by (rule W6_cong[of ?c cs, THEN iffD2]) (simp_all add: W(7) f)
  have w7: "W7 ?c"
    unfolding W7_def wl_inv_def
  proof (intro impI ballI allI)
    fix r k assume okc: "ok ?c" and r: "r ∈ db_refs ?c" and k: "k < 2"
      and p: "lit_neg (clits ?c r ! k) ∈ set (take (qh ?c) (trail ?c))"
    have cl: "clits ?c = clits cs" "db_refs ?c = db_refs cs" using f by (simp_all add: clits_def cl_def db_refs_def fun_eq_iff)
    have p1: "lit_neg (clits cs r ! k) ∈ set (take ?b ?M)" using p f cl by simp
    then have p2: "lit_neg (clits cs r ! k) ∈ set (take Q ?M)"
      using bq by (meson set_take_subset_set_take subsetD)
    have okcs: "ok cs" and rcs: "r ∈ db_refs cs" using okc r f cl by simp_all
    obtain K where K: "K ∈ set (clits cs r)" "K ∈ set ?M"
      "lv cs (lit_var K) ≤ lv cs (lit_var (clits cs r ! k))"
      using wq[OF okcs] rcs k p2 unfolding wl_inv_def by blast
    from p1 obtain j where j: "j < ?b" "?M ! j = lit_neg (clits cs r ! k)"
      using bM by (auto simp: in_set_conv_nth)
    have lvp: "lv cs (lit_var (clits cs r ! k)) ≤ lev" using lv_le[OF j(1)] j(2) by simp
    obtain i where i: "i < length ?M" "?M ! i = K" using K(2) by (auto simp: in_set_conv_nth)
    have "level_at cs i ≤ lev" using lv_trail[OF W(3) i(1)] i(2) K(3) lvp by simp
    then have "i < ?b" using below_boundary_iff[OF W(3) lev] by simp
    then have "K ∈ set (take ?b ?M)" using i bM by (metis in_set_conv_nth length_take min_absorb2 nth_take)
    then show "∃K∈set (clits ?c r). K ∈ set (trail ?c) ∧ lv ?c (lit_var K) ≤ lv ?c (lit_var (clits ?c r ! k))"
      using K f cl lvc by auto
  qed
  have w8: "W8 ?c"
    unfolding W8_def f
  proof (intro conjI allI impI)
    show "length IX = nv cs" using hp W(8) by (simp add: cancel_heap_def W8_def)
    show "heap_keys_ok H IX" using hp by (simp add: cancel_heap_def)
  next
    fix v assume v: "v < nv cs" "cancel_ass cs ?b ! v = 2 ∧ dec cs ! v = 1"
    show "int v ∈ set H"
    proof (cases "v ∈ ?D")
      case True
      then obtain i where "?b ≤ i" "i < length ?M" "v = lit_var (?M ! i)" by auto
      then show ?thesis using hp v by (auto simp: cancel_heap_def)
    next
      case False
      then have "ass cs ! v = 2" using v lens by (simp add: nth_cancel_ass)
      then show ?thesis using W(8) v hp by (auto simp: W8_def cancel_heap_def)
    qed
  qed
  have w9: "W9 ?c" by (rule W9_cong[of ?c cs, THEN iffD2]) (simp_all add: W(9) f)
  have w10: "W10 ?c" by (rule W10_cong[of ?c cs, THEN iffD2]) (simp_all add: W(10) f)
  show ?thesis using w0 w1 w2 w3 w4 w6 w7 w8 w9 w10 by (simp add: wfc_def)
qed

text ‹As ‹cancel_wf› (Assign_Steps.thy:905).›
theorem cancel_swf:
  assumes w: "swf H0 R X Z cs" and hp: "cancel_heap cs lev H IX"
  shows "swf H0 R X Z (cancel cs lev H IX)"
proof (cases "lev < dl cs")
  case True
  let ?d = "SD R cs"
  have c: "wfc ?d" by (rule swf_wfcD[OF w])
  note W = wfcD[OF c]
  have lev: "lev < dl ?d" using True by simp
  have b: "nat (tlim ?d ! lev) ≤ qh ?d"
    using boundary_le_tlast[OF W(3) lev] W(4) by (simp add: W3_def)
  have hp': "cancel_heap ?d lev H IX" using hp by (simp add: cancel_heap_def)
  have c7: "wfc7 ?d" using c by (simp add: wfc_wfc7)
  have wq: "ok ?d ⟹ wl_inv (qh ?d) ?d" using W(8) by (simp add: W7_def)
  show ?thesis
  proof (rule swf_transfer[OF w])
    show "wfc (SD R (cancel cs lev H IX))"
      unfolding SD_comm by (rule cancel_wfc_gen[OF c7 lev wq b hp'])
  qed (use True in ‹simp_all add: cancel_def›)
qed (use w in ‹simp add: cancel_noop›)

end
