(* WP5 Simp_Subsume: total runs_to spec of ms_simp_backward_subsumption_verbose'
   (c/minisat_simp.c, with change A11 on the interrupt exit) and of the
   wrapper ms_simp_backward_subsumption'.

   Invariant inside the loop (isabelle/SR3_DESIGN.md 2(b)): simp_wfB L B,
   i.e. the relaxed watch invariant swfB L B (Simp_Strengthen), bfree L B R,
   tlim = [] and simp_wf_full of the state with qh := 0 (the "qh := 0
   device": wl_inv 0 is vacuous, and no other conjunct of simp_wf_full reads
   qh, so every simp_wf_full step lemma applies to the qh := 0 copy). *)
theory Simp_Subsume
  imports Simp_Strengthen Simp_Inv
begin

ML ‹
fun short_goals ctxt st n =
  let val gs = Thm.prems_of st
  in writeln (cat_lines (map_index (fn (i, g) =>
       let val s = Protocol_Message.clean_output (Syntax.string_of_term ctxt (Logic.strip_assums_concl g))
       in string_of_int (i + 1) ^ ": " ^ (if size s > n then String.substring (s, 0, n) ^ " ..." else s) end) gs))
  end
›
ML ‹
fun short_prems ctxt st n =
  case Thm.prems_of st of [] => writeln "no goals" | g :: _ =>
  let val ps = Logic.strip_assums_hyp g
      val vs = map fst (Logic.strip_params g)
  in writeln (cat_lines (("params: " ^ commas vs) :: map_index (fn (i, p) =>
       let val s = Protocol_Message.clean_output (Syntax.string_of_term ctxt p)
       in "P" ^ string_of_int (i + 1) ^ ": " ^ (if size s > n then String.substring (s, 0, n) ^ " ..." else s) end) ps))
  end
›
method_setup sgp = ‹Scan.lift (Scan.optional Parse.nat 150) >> (fn n => fn ctxt =>
  SIMPLE_METHOD (fn st => (short_prems ctxt st n; Seq.single st)))›

method_setup sg = ‹Scan.lift (Scan.optional Parse.nat 200) >> (fn n => fn ctxt =>
  SIMPLE_METHOD (fn st => (short_goals ctxt st n; Seq.single st)))›

section ‹The ‹qh := 0› device›

definition qh0 :: "sst ⇒ sst" where
  "qh0 S = S⦇sb := (sb S)⦇qh := 0⦈⦈"

lemma slive_qh [simp]: "slive (S⦇sb := (sb S)⦇qh := n⦈⦈) = slive S"
  by (simp add: slive_def fun_eq_iff alive_def cl_def)

lemma scur_qh [simp]: "scur (S⦇sb := (sb S)⦇qh := n⦈⦈) = scur S"
  by (simp add: scur_def clits_def cl_def)

lemma sv_qh [simp]: "sv (S⦇sb := (sb S)⦇qh := n⦈⦈) = sv S"
  by (simp add: sv_def selim_def sfroz_def sdec_def)

lemma simp_wf_full_qh:
  assumes w: "simp_wf_full H F R X Z S" and s: "swf H R X Z ((sb S)⦇qh := n⦈)"
  shows "simp_wf_full H F R X Z (S⦇sb := (sb S)⦇qh := n⦈⦈)"
  using w s
  by (auto simp: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def simp_lens_def slen_ok_def
      occ_ext_def occ_inv_def queue_ok_def clits_def cl_def)

lemma swfB_mono: "swfB L B' H R X Z cs ⟹ B ≤ B' ⟹ swfB L B H R X Z cs"
  unfolding swfB_def W7B_def using wl_invB_mono by blast

lemma swfB_qh0: "swfB L B H R X Z cs ⟹ tlim cs = [] ⟹ swf H R X Z (cs⦇qh := 0⦈)"
  using swfB_rewind[OF swfB_mono[of L B H R X Z cs 0]] by simp

lemma swf_qh0: "swf H R X Z cs ⟹ tlim cs = [] ⟹ swf H R X Z (cs⦇qh := 0⦈)"
  using swfB_qh0[OF swf_swfB] by blast

section ‹The loop invariant›

definition simp_wfB :: "int ⇒ nat ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ 32 word set ⇒ sst ⇒ bool" where
  "simp_wfB L B H F R X Z S ⟷
     swfB L B H R X Z (sb S) ∧ simp_wf_full H F R X Z (qh0 S) ∧ tlim (sb S) = [] ∧ bfree L B R (sb S)"

lemma simp_wfBD:
  assumes w: "simp_wfB L B H F R X Z S"
  shows "swfB L B H R X Z (sb S)" "simp_wf_full H F R X Z (qh0 S)" "tlim (sb S) = []" "bfree L B R (sb S)"
    "simp_inv F S" "¬ failed (sb S)" "nv (sb S) < 2^31"
proof -
  have f: "simp_wf_full H F R X Z (qh0 S)" using w by (simp add: simp_wfB_def)
  show "swfB L B H R X Z (sb S)" "simp_wf_full H F R X Z (qh0 S)" "tlim (sb S) = []" "bfree L B R (sb S)"
    using w by (simp_all add: simp_wfB_def)
  have "simp_inv F (qh0 S)" by (rule simp_wfD(2)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF f]]])
  then show "simp_inv F S" by (simp add: qh0_def simp_inv_def occ_inv_def queue_ok_def clits_def cl_def)
  show "¬ failed (sb S)" "nv (sb S) < 2^31" using simp_wf_fullD(4,5)[OF f] by (simp_all add: qh0_def)
qed

lemma simp_wfB_entry:
  assumes "simp_wf_full H F R X Z S" "tlim (sb S) = []" "bfree L B R (sb S)"
  shows "simp_wfB L B H F R X Z S"
  using assms simp_wf_full_qh[OF assms(1) swf_qh0[OF simp_wf_fullD(3)[OF assms(1)] assms(2)]]
    swf_swfB[OF simp_wf_fullD(3)[OF assms(1)]]
  by (simp add: simp_wfB_def qh0_def)

lemma qh0_back: "(qh0 S)⦇sb := (sb (qh0 S))⦇qh := qh (sb S)⦈⦈ = S"
  by (simp add: qh0_def)

lemma simp_wfB_full:
  assumes w: "simp_wfB L B H F R X Z S" and s: "swf H R X Z ((sb S)⦇qh := n⦈)"
  shows "simp_wf_full H F R X Z (S⦇sb := (sb S)⦇qh := n⦈⦈)"
proof -
  have "simp_wf_full H F R X Z (qh0 S)" using w by (simp add: simp_wfB_def)
  from simp_wf_full_qh[OF this, of n] s show ?thesis by (simp add: qh0_def)
qed

lemma simp_wfB_exit:
  assumes w: "simp_wfB L B H F R X Z S" and b: "length (trail (sb S)) ≤ B"
  shows "simp_wf_full H F R X Z S"
proof -
  have s: "swf H R X Z (sb S)" using swfB_exit[OF b simp_wfBD(1)[OF w]] .
  show ?thesis using simp_wfB_full[OF w, of "qh (sb S)"] s by simp
qed

text ‹The interrupt exit (A11): ‹qh := min qh B›.›
lemma simp_wfB_rewind:
  assumes w: "simp_wfB L B H F R X Z S"
  shows "simp_wf_full H F R X Z (S⦇sb := (sb S)⦇qh := min (qh (sb S)) B⦈⦈)"
  by (rule simp_wfB_full[OF w swfB_rewind[OF simp_wfBD(1,3)[OF w]]])

section ‹Live clauses under ‹swfB››

lemma swfB_live:
  assumes w: "swfB L B H R X Z cs" and u: "u ∈ set (cls cs)" "u ∉ R"
  shows "alive (ar cs) u" "c_mark (cl cs u) = 0" "u ∈ arefs (ar cs)" "2 ≤ length (clits cs u)"
    "∀l∈set (clits cs u). valid_lit (nv cs) l" "distinct (map lit_var (clits cs u))"
proof -
  have W5: "SW5 R X Z cs" by (rule swfBD(6)[OF w])
  have d: "u ∈ db_refs (SD R cs)" using u by (simp add: db_refs_drop)
  show "alive (ar cs) u" "c_mark (cl cs u) = 0" "2 ≤ length (clits cs u)"
    "∀l∈set (clits cs u). valid_lit (nv cs) l" "distinct (map lit_var (clits cs u))"
    using W5 d unfolding SW5_def by blast+
  then show "u ∈ arefs (ar cs)" by (simp add: alive_def)
qed

lemma slive_swfB:
  assumes w: "swfB L B H R X Z (sb S)"
  shows "slive S u ⟷ u ∈ set (cls (sb S)) ∧ u ∉ R"
proof
  assume "slive S u"
  then have u: "u ∈ set (cls (sb S))" "alive (ar (sb S)) u" by (simp_all add: slive_def)
  have "u ∉ R" using u(2) swfBD(6)[OF w] unfolding SW5_def by blast
  then show "u ∈ set (cls (sb S)) ∧ u ∉ R" using u by simp
next
  assume "u ∈ set (cls (sb S)) ∧ u ∉ R"
  then show "slive S u" using swfB_live(1,2)[OF w] by (simp add: slive_def)
qed

section ‹Removal (subsumption, line 480) under ‹simp_wfB››

lemma rml_sb: "rml Ls n ss ss' ⟹ rml Ls n (ss⦇sb := c⦈) (ss'⦇sb := c⦈)"
proof (induct Ls arbitrary: ss)
  case (Cons l Ls)
  obtain s1 where a: "rml_step l n ss s1" "rml Ls n s1 ss'" using Cons(2) by auto
  obtain HS IX where h: "length IX ≤ n"
    "s1 = (if snd (s_occ ss ! lit_var l)
           then ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈
           else smudge_eff (ss⦇s_nocc := (s_nocc ss)[nat l := s_nocc ss ! nat l - 1], s_eheap := HS, s_eix := IX⦈) (lit_var l))"
    using a(1) unfolding rml_step_def Let_def by blast
  have "rml_step l n (ss⦇sb := c⦈) (s1⦇sb := c⦈)"
    unfolding rml_step_def Let_def
    by (rule exI[of _ HS], rule exI[of _ IX]) (simp add: h smudge_eff_def)
  then show ?case using Cons(1)[OF a(2)] by auto
qed simp

lemma detach_eff_qh: "detach_eff (cs⦇qh := n⦈) r = (detach_eff cs r)⦇qh := n⦈"
  by (simp add: detach_eff_def Let_def mark_dirty_def)

lemma locked_qh: "locked (cs⦇qh := n⦈) r = locked cs r"
  by (simp add: locked_def true_lit_def)

lemma remove_eff_qh: "remove_eff (cs⦇qh := n⦈) r = (remove_eff cs r)⦇qh := n⦈"
  by (cases "locked (detach_eff cs r) r") (simp_all add: remove_eff_def Let_def detach_eff_qh locked_qh cl_def)

lemma bfree_remove:
  assumes w: "swfB L B H R X Z cs" and bf: "bfree L B' R cs" and xc: "x ∈ set (cls cs)" and xR: "x ∉ R"
  shows "bfree L B' (insert x R) (remove_eff cs x)"
  unfolding bfree_def
proof (intro ballI impI)
  fix u l assume u: "u ∈ set (cls (remove_eff cs x))" "u ∉ insert x R" "small L (remove_eff cs x) u"
    and l: "l ∈ set (clits (remove_eff cs x) u)"
  have aw: "arena_wf' (ar cs)" by (rule SW5_arena[OF swfBD(6)[OF w]])
  have uc: "u ∈ set (cls cs)" using u by simp
  have e: "clits (remove_eff cs x) u = clits cs u"
    using remove_alive_w2(3)[OF aw swfB_live(3)[OF w xc xR] swfB_live(3)[OF w uc] ] u(2) by (simp add: clits_def)
  have uR: "u ∉ R" using u(2) by simp
  have "small L cs u" using u(3) e by (simp add: small_def)
  then show "lit_neg l ∉ set (take B' (trail (remove_eff cs x)))"
    using bf uc uR l e unfolding bfree_def by simp
qed

lemma simp_wfB_remove:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
    and xc: "x ∈ set (cls (sb ss))" and xR: "x ∉ R"
    and rm: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1"
    and w': "swfB L B H (insert x R) X Z (remove_eff (sb ss) x)"
    and sub: "∃D∈set (scur (ss1⦇sb := remove_eff (sb ss) x⦈)). set D ⊆ set (clits (sb ss) x)"
  shows "simp_wfB L B H F (insert x R) X Z (ss1⦇sb := remove_eff (sb ss) x⦈)"
proof -
  note W = simp_wfBD[OF w]
  let ?c0 = "(sb ss)⦇qh := 0⦈"
  have e0: "qh0 ss = ss⦇sb := ?c0⦈" by (simp add: qh0_def)
  have rm0: "rml (clits (sb (qh0 ss)) x) (nv (sb (qh0 ss))) (qh0 ss) (ss1⦇sb := ?c0⦈)"
    using rml_sb[OF rm, of ?c0] by (simp add: e0)
  have t0: "tlim (remove_eff (sb ss) x) = []" using W(3) by simp
  have w0: "swf H (insert x R) X Z (remove_eff (sb (qh0 ss)) x)"
    using swfB_qh0[OF w' t0] by (simp add: qh0_def remove_eff_qh)
  have sub0: "∃D∈set (scur ((ss1⦇sb := ?c0⦈)⦇sb := remove_eff (sb (qh0 ss)) x⦈)). set D ⊆ set (clits (sb (qh0 ss)) x)"
    using sub scur_qh[where S="ss1⦇sb := remove_eff (sb ss) x⦈" and n=0] by (simp add: qh0_def remove_eff_qh)
  have f: "simp_wf_full H F (insert x R) X Z ((ss1⦇sb := ?c0⦈)⦇sb := remove_eff (sb (qh0 ss)) x⦈)"
    by (rule simp_wf_full_remove[OF W(2) _ _ _ rm0 w0 sub0]) (use us xc xR in ‹simp_all add: qh0_def›)
  have f': "simp_wf_full H F (insert x R) X Z (qh0 (ss1⦇sb := remove_eff (sb ss) x⦈))"
    using f by (simp add: qh0_def remove_eff_qh)
  show ?thesis
    unfolding simp_wfB_def using w' f' t0 bfree_remove[OF W(1) W(4) xc xR] by simp
qed

lemma slits_remove:
  assumes aw: "arena_wf' (ar (sb S))" and xa: "x ∈ arefs (ar (sb S))" and e: "sb S' = remove_eff (sb S) x"
    and sl: "slive S x" and len: "0 < length (clits (sb S) x)"
  shows "slits S' < slits S"
proof -
  note L = slive_remove[OF aw xa e]
  have c: "clits (sb S') = clits (sb S)" "cls (sb S') = cls (sb S)" by (simp_all add: e)
  have xc: "x ∈ set (cls (sb S))" using sl by (simp add: slive_def)
  show ?thesis
    unfolding slits_def c
    by (rule sum_list_filter_less[OF _ xc]) (use L sl len in auto)
qed


lemma lv_root_tlim: "W2 cs ⟹ tlim cs = [] ⟹ l ∈ set (trail cs) ⟹ lv cs (lit_var l) = 0"
  by (auto simp: W2_def lv_def level_at_def dl_def in_set_conv_nth)

lemma lk_root: "W2 cs ⟹ tlim cs = [] ⟹ locked cs x ⟹ lv cs (lit_var (clits cs x ! 0)) = 0"
  by (auto simp: locked_def true_lit_def intro: lv_root_tlim)

text ‹Removal at the C level under ‹simp_wfB›: the subsuming clause ‹D› is
  another live clause or a root unit, so it is still current afterwards.›
corollary ms_simp_remove_clause'_wfB:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
    and sub: "∃D. (D ∈ set (map (clits (sb ss)) (filter (λu. slive ss u ∧ u ≠ x) (cls (sb ss)))) ∨
                   D ∈ set (units (root (α (sb ss))))) ∧ set D ⊆ set (clits (sb ss) x)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     ((res = Result 1 ∧ simp_step q s t ∧
      (∃ss1. rml (clits (sb ss) x) (nv (sb ss)) ss ss1 ∧
             sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             simp_wfB L B H F (insert x R) X Z (ss1⦇sb := remove_eff (sb ss) x⦈) ∧
             slits (ss1⦇sb := remove_eff (sb ss) x⦈) < slits ss)) ∨
     (res = Result 0 ∧ Dead t (bp q)))⦄"
proof -
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  have lk: "locked (sb ss) x ⟹ lv (sb ss) (lit_var (clits (sb ss) x ! 0)) = 0"
    by (rule lk_root[OF swfBD(3)[OF W(1)] W(3)])
  note F = simp_wf_fullD[OF W(2)]
  have L: "length (s_nocc ss) = 2 * nv (sb ss)" "length (s_eix ss) ≤ nv (sb ss)"
    using F(8,9) us by (simp_all add: qh0_def)
  have O: "s_use_simp ss ⟹ length (s_occ ss) = nv (sb ss) ∧ nv (sb ss) ≤ length (s_frozen ss) ∧
                            nv (sb ss) ≤ length (s_elim ss)" using F(6,7,12) by (simp add: qh0_def)
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have xa: "x ∈ arefs (ar (sb ss))" by (rule swfB_live(3)[OF W(1) xR])
  have l2: "0 < length (clits (sb ss) x)" using swfB_live(4)[OF W(1) xR] by linarith
  show ?thesis
    apply (rule runs_to_weaken[OF ms_simp_remove_clause'_spec_kB[OF r k ed W(1) xR lk L O]])
      apply assumption
     apply assumption
    apply (elim conjE disjE exE)
    subgoal premises P for res t ss1
    proof -
    have kt: "sskeep q inz t" and r1: "sr.simp_rep t q (ss1⦇sb := remove_eff (sb ss) x⦈)"
      and w1: "swfB L B H (insert x R) X Z (remove_eff (sb ss) x)" using P by simp_all
    have rm: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1" using P(4) us by simp
    let ?S = "ss1⦇sb := remove_eff (sb ss) x⦈"
    have bs1: "sb ss1 = sb ss" using rml_ok[OF rm] O[OF us] swfB_live(5)[OF W(1) xR]
      by (auto simp: rml_ok_def valid_lit_def)
    have SL: "slive ?S u ⟷ slive ss1 u ∧ u ≠ x" for u
      using slive_remove[of ss1 x ?S] aw xa bs1 by simp
    have sl1: "slive ss1 = slive ss" using bs1 by (simp add: slive_def fun_eq_iff)
    have sub': "∃D∈set (scur ?S). set D ⊆ set (clits (sb ss) x)"
    proof -
      obtain D where D: "D ∈ set (map (clits (sb ss)) (filter (λu. slive ss u ∧ u ≠ x) (cls (sb ss)))) ∨
                         D ∈ set (units (root (α (sb ss))))" and Ds: "set D ⊆ set (clits (sb ss) x)"
        using sub by blast
      have "D ∈ set (scur ?S)" using D SL sl1 by (auto simp: scur_def)
      then show ?thesis using Ds by blast
    qed
    have wB: "simp_wfB L B H F (insert x R) X Z ?S"
      by (rule simp_wfB_remove[OF w us xR rm w1 sub'])
    have "slits ?S < slits ss1"
      by (rule slits_remove[of ss1 x ?S]) (use aw xa bs1 xl sl1 l2 in simp_all)
    moreover have "slits ss1 = slits ss" using bs1 sl1 by (simp add: slits_def)
    ultimately have slt: "slits ?S < slits ss" by simp
    show ?thesis using P kt rm r1 wB slt by auto
    qed
    subgoal by simp
    done
qed

section ‹End of a dummy-unit pass (SR3_DESIGN.md 2(b))›

lemma simp_wfB_dummy:
  assumes w: "simp_wfB L B H F R X Z ss" and b: "B < length (trail (sb ss))"
    and nx: "∀u. slive ss u ⟶ small L (sb ss) u ⟶ lit_neg (trail (sb ss) ! B) ∉ set (clits (sb ss) u)"
  shows "simp_wfB L (Suc B) H F R X Z ss"
proof -
  note W = simp_wfBD[OF w]
  let ?cs = "sb ss"
  have nx': "∀u∈set (cls ?cs). u ∉ R ⟶ small L ?cs u ⟶ lit_neg (trail ?cs ! B) ∉ set (clits ?cs u)"
    using nx slive_swfB[OF W(1)] by blast
  have bf: "bfree L (Suc B) R ?cs" by (rule bfree_dummy[OF W(4) b nx'])
  have W7: "W7B L (Suc B) (SD R ?cs)"
    unfolding W7B_def
  proof
    assume ok: "ok (SD R ?cs)"
    have wi: "wl_invB L B (qh (SD R ?cs)) (SD R ?cs)" using swfBD(9)[OF W(1)] ok by (simp add: W7B_def)
    show "wl_invB L (Suc B) (qh (SD R ?cs)) (SD R ?cs)"
    proof (rule wl_invB_dummy[OF wi])
      show "B < length (trail (SD R ?cs))" using b by simp
      show "∀r∈set (cls (SD R ?cs)). small L (SD R ?cs) r ⟶ lit_neg (trail (SD R ?cs) ! B) ∉ set (clits (SD R ?cs) r)"
        using nx' by (simp add: Simp_State.drop_refs_def small_def)
      show "∀r∈db_refs (SD R ?cs). 2 ≤ length (clits (SD R ?cs) r)"
        using swfBD(6)[OF W(1)] unfolding SW5_def by simp
    qed
  qed
  have "swfB L (Suc B) H R X Z ?cs" using W(1) W7 by (simp add: swfB_def)
  then show ?thesis using w bf by (simp add: simp_wfB_def)
qed


section ‹The interrupt exit: the sticky flag (A11)›

lemma cfgU_sel [simp]:
  "lv (cs⦇cfg := c⦈) = lv cs" "dl (cs⦇cfg := c⦈) = dl cs" "tlast (cs⦇cfg := c⦈) = tlast cs"
  "level_at (cs⦇cfg := c⦈) = level_at cs" "clits (cs⦇cfg := c⦈) = clits cs" "cl (cs⦇cfg := c⦈) = cl cs"
  "db_refs (cs⦇cfg := c⦈) = db_refs cs" "SD R (cs⦇cfg := c⦈) = (SD R cs)⦇cfg := c⦈"
  "α (cs⦇cfg := c⦈) = α cs"
  by (simp_all add: lv_def dl_def tlast_def level_at_def clits_def cl_def db_refs_def
      Simp_State.drop_refs_def fun_eq_iff α_def rootlen_def)

lemma wl_inv_cfg [simp]: "wl_inv Q (cs⦇cfg := c⦈) = wl_inv Q cs"
  by (simp add: wl_inv_def)

lemma slive_cfg [simp]: "slive (S⦇sb := (sb S)⦇cfg := c⦈⦈) = slive S"
  by (simp add: slive_def fun_eq_iff alive_def cl_def)

lemma scur_cfg [simp]: "scur (S⦇sb := (sb S)⦇cfg := c⦈⦈) = scur S"
  by (simp add: scur_def clits_def cl_def)

lemma sv_cfg [simp]: "sv (S⦇sb := (sb S)⦇cfg := c⦈⦈) = sv S"
  by (simp add: sv_def selim_def sfroz_def sdec_def)

lemma swf_intr: "swf H R X Z cs ⟹ swf H R X Z (cs⦇cfg := (cfg cs)⦇asynch_interrupt := b⦈⦈)"
  unfolding swf_def by (simp add: W0_def W1_def W2_def W3_def W4_def SW5_def W6_def SWX_def W7_def W8_def W9_def
      W10_def SW11_def)

lemma simp_wf_full_intr:
  assumes w: "simp_wf_full H F R X Z S"
  shows "simp_wf_full H F R X Z (S⦇sb := (sb S)⦇cfg := (cfg (sb S))⦇asynch_interrupt := b⦈⦈⦈)"
  using w swf_intr[OF simp_wf_fullD(3)[OF w], of b]
  by (auto simp: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def simp_lens_def slen_ok_def
      occ_ext_def occ_inv_def queue_ok_def clits_def cl_def)


lemma simp_wf_full_queue_nil:
  assumes w: "simp_wf_full H F R X Z S"
  shows "simp_wf_full H F R X Z (S⦇s_queue := []⦈)"
proof -
  have sl: "slive (S⦇s_queue := []⦈) = slive S" by (simp add: slive_def fun_eq_iff)
  have sv: "sv (S⦇s_queue := []⦈) = sv S" "slive (S⦇s_queue := []⦈) = slive S"
    using sl by (simp_all add: sv_def scur_def selim_def sfroz_def sdec_def)
  show ?thesis
    using w sv by (auto simp: simp_wf_full_def simp_wf_occ_def simp_wf_def simp_inv_def simp_lens_def slen_ok_def
      occ_ext_def occ_inv_def queue_ok_def)
qed

text ‹The state after the interrupt exit (C lines 413-431): queue cleared,
  sticky flag set, ‹qhead› rewound to ‹bwdsub_assigns = B›.›
theorem simp_wfB_interrupt:
  assumes w: "simp_wfB L B H F R X Z S"
  shows "simp_wf_full H F R X Z
           (S⦇sb := (sb S)⦇qh := min (qh (sb S)) B, cfg := (cfg (sb S))⦇asynch_interrupt := True⦈⦈, s_queue := []⦈)"
proof -
  let ?S1 = "S⦇sb := (sb S)⦇qh := min (qh (sb S)) B⦈⦈"
  have w1: "simp_wf_full H F R X Z ?S1" by (rule simp_wfB_rewind[OF w])
  have w2: "simp_wf_full H F R X Z (?S1⦇sb := (sb ?S1)⦇cfg := (cfg (sb ?S1))⦇asynch_interrupt := True⦈⦈⦈)"
    by (rule simp_wf_full_intr[OF w1])
  have w3: "simp_wf_full H F R X Z ((?S1⦇sb := (sb ?S1)⦇cfg := (cfg (sb ?S1))⦇asynch_interrupt := True⦈⦈⦈)⦇s_queue := []⦈)"
    by (rule simp_wf_full_queue_nil[OF w2])
  show ?thesis using w3 by simp
qed

section ‹The function as AutoCorres2 produces it›

text ‹The dummy-unit load (C lines 433-441).›
definition bs_dummy :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr ⇒ (8 word + 'a, unit, lifted_globals) exn_monad" where
  "bs_dummy solver bs ≡ do {
     guard (λs. IS_VALID(MsSimpSolver_C) s solver);
     reference ← gets (λs. bwdsub_tmpunit_C (heap_MsSimpSolver_C s solver));
     dummy ← gets_the (ms_arena_get' (sar bs) reference);
     ret ← liftE (do { guard (λs. dummy ≠ NULL ⟶ IS_VALID(MsClause_C) s dummy);
                       gets (λs. if dummy = NULL ∨ lsize s dummy ≠ 1 then (1::int) else 0) });
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                  (gets (λs. if sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) = INT_MAX then 1 else 0)));
     unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
     liftE (do { guard (λs. 0 ≤ 2147483649 + sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)));
                 guard (λs. sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)) < INT_MAX) });
     assigned ← gets (λs. sint (bwdsub_assigns_C (heap_MsSimpSolver_C s solver)));
     modify (λs. heap_MsSimpSolver_C_map solver (λ_. bwdsub_assigns_C_update (λa. a + 1) (heap_MsSimpSolver_C s solver)) s);
     liftE (do { guard (λs. IS_VALID(MsClause_C) s dummy);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s dummy)))));
                 guard (λs. IS_VALID(MsSolver_C) s bs);
                 guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s bs)) +⇩p assigned))) });
     modify (λs. heap_w32_update (λa. a(outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s dummy))) :=
                     a (outp (MsIntVec_C.data_C (trail_C (heap_MsSolver_C s bs)) +⇩p assigned)))) s);
     ret'_Bool'1 ← liftE (ms_clause_calc_abstraction' dummy);
     ret ← liftE (condition (λs. ret'_Bool'1 = 0) (return 1)
             (do { value ← gets (λs. bwdsub_tmpunit_C (heap_MsSimpSolver_C s solver));
                   ret'_Bool'2 ← ms_queue_insert' (sque solver) value;
                   return (if ret'_Bool'2 = 0 then (1::int) else 0) }));
     unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) })
   }"

text ‹One subsumption attempt of the candidate at ‹refs[j]› (C lines 475-488),
  with the result cell ‹result⇩p›.›
definition bs_try :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ MsClause_C ptr ⇒ 32 word ptr ⇒
    64 word ⇒ int ⇒ int ⇒ int ⇒ MsLit_C ptr ⇒ ((8 word + 'a) + 'b, int × 8 word × int, lifted_globals) exn_monad" where
  "bs_try solver out bs clause candidate refs j best deleted_literals subsumed result⇩p ≡ do {
    ret'_Bool'1 ← liftE (ms_clause_subsumes' clause candidate result⇩p);
    when (ret'_Bool'1 = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
    p ← gets (λs. heap_MsLit_C s result⇩p);
    ret'_Bool'1 ← return (ms_lit_equal' p (MsLit_C 0xFFFFFFFE));
    condition (λs. ret'_Bool'1 ≠ 0)
      (do {
         when (subsumed = INT_MAX) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
         liftE (do { guard (λs. 0 ≤ 2147483649 + subsumed); guard (λs. subsumed < INT_MAX) });
         reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
         ret'_Bool'1 ← liftE (ms_simp_remove_clause' solver reference);
         when (ret'_Bool'1 = 0) (throw (Inl (Inl 0)));
         return (deleted_literals, 0, subsumed + 1)
       })
      (do {
         p ← gets (λs. heap_MsLit_C s result⇩p);
         ret'_Bool'1 ← return (ms_lit_equal' p (MsLit_C (- 1)));
         (deleted_literals, repeat) ←
           condition (λs. ret'_Bool'1 = 0)
             (do {
                when (deleted_literals = INT_MAX) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
                liftE (do { guard (λs. 0 ≤ 2147483649 + deleted_literals); guard (λs. deleted_literals < INT_MAX) });
                heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV)
                 (λconsistent⇩p. do {
                     p ← gets (λs. heap_MsLit_C s result⇩p);
                     ret'struct_MsLit_C'1 ← return (ms_lit_neg' p);
                     reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
                     ret'_Bool'1 ← liftE (ms_simp_strengthen_clause' solver reference ret'struct_MsLit_C'1 consistent⇩p);
                     when (ret'_Bool'1 = 0) (throw (Inl (Inl 0)));
                     guard (λs. IS_VALID(8 word) s consistent⇩p);
                     condition (λs. heap_w8 s consistent⇩p = 0)
                       (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 0))); throw (Inl (Inl 1)) })
                       skip;
                     liftE (do { guard (λs. IS_VALID(MsLit_C) s result⇩p);
                                 guard (λs. - INT_MAX - 1 ≤ lit_of (heap_MsLit_C s result⇩p) sdiv 2);
                                 guard (λs. lit_of (heap_MsLit_C s result⇩p) sdiv 2 ≤ INT_MAX);
                                 repeat ← gets (λs. sint (x_C (heap_MsLit_C s result⇩p) sdiv 2) = best);
                                 return (deleted_literals + 1, if repeat then 1 else 0) })
                   })
              })
             (return (deleted_literals, 0));
         return (deleted_literals, repeat, subsumed)
       })
  }"

text ‹The body of the loop over the occurrence list of ‹best› (C lines 468-491).›
definition bs_jbody :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ 32 word ptr ⇒
    MsCRefVec_C ptr ⇒ 32 word ptr ⇒ int ⇒ int ⇒ int × 64 word × int ⇒
    ((8 word + 'a) + int × int × int, int × 64 word × int, lifted_globals) exn_monad" where
  "bs_jbody solver out bs clause reference⇩p list refs best cnt ≡ (λ(deleted_literals, j, subsumed). do {
     guard (λs. IS_VALID(MsClause_C) s clause);
     condition (λs. mark_C (heap_MsClause_C s clause) ≠ 0)
       (throw (Inr (cnt, deleted_literals, subsumed)))
       skip;
     guard (λs. IS_VALID(32 word) s (refs +⇩p uint j));
     reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
     candidate ← gets_the (ms_arena_get' (sar bs) reference);
     when (candidate = NULL) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
     guard (λs. IS_VALID(MsClause_C) s candidate);
     ret ← gets (λs. mark_C (heap_MsClause_C s candidate) = 0);
     ret ← liftE (do { guard (λs. ret ⟶ IS_VALID(32 word) s reference⇩p);
                       gets (λs. if ret ∧ heap_w32 s (refs +⇩p uint j) ≠ heap_w32 s reference⇩p then (1::int) else 0) });
     ret ← liftE (condition (λs. ret ≠ 0)
                    (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                          ret ← gets (λs. subsumption_lim_C (heap_MsSimpSolver_C s solver) = - 1);
                          condition (λs. ret) (return 1)
                            (gets (λs. if sint (UCAST(64 → 32 signed) (lsize s candidate)) < sint (subsumption_lim_C (heap_MsSimpSolver_C s solver))
                                       then 1 else 0)) })
                    (return (0::int)));
     (deleted_literals, repeat, subsumed) ←
       condition (λs. ret ≠ 0)
         (heap_MsLit_C.guard_with_fresh_stack_ptr 1 (λt. UNIV)
           (bs_try solver out bs clause candidate refs j best deleted_literals subsumed))
         (return (deleted_literals, 0, subsumed));
     liftE (do { j ← return (if repeat = 0 then j + 1 else j);
                 (deleted_literals, j, subsumed) ← return (deleted_literals, j, subsumed);
                 guard (λs. IS_VALID(MsCRefVec_C) s list);
                 return (deleted_literals, j, subsumed) })
   })"

text ‹The body of the loop choosing the variable ‹best› with the shortest
  occurrence list (C lines 460-464).›
definition bs_bbody :: "MsSimpSolver_C ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ MsOccurrence_C ptr ⇒ int × 64 word ⇒
    (8 word + 'a, int × 64 word, lifted_globals) exn_monad" where
  "bs_bbody solver bs clause occurs ≡ (λ(best, i). do {
     guard (λs. IS_VALID(32 word) s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i)));
     literal ← gets (λs. sint (heap_w32 s (outp (MsIntVec_C.data_C (literals_C (heap_MsClause_C s clause)) +⇩p uint i))));
     liftE (do { guard (λs. - INT_MAX - 1 ≤ literal sdiv 2); guard (λ_. literal sdiv 2 ≤ INT_MAX) });
     var ← return (literal sdiv 2);
     ret ← liftE (condition (λs. literal < 0) (return (1::int))
                  (do { ret'_Bool'1 ← simp_var' solver var; return (if ret'_Bool'1 = 0 then 1 else 0) }));
     ret ← liftE (condition (λs. ret ≠ 0) (return ret)
                  (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                        gets (λs. if MsOccurrenceVec_C.size_C (occurs_C (heap_MsSimpSolver_C s solver)) ≤ SCAST(32 signed → 64) (word_of_int var)
                                  then 1 else 0) }));
     unless (ret = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl ret) });
     liftE (do {
       ret ← condition (λs. best < 0) (return (1::int))
               (do { x ← guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p best));
                     guard (λs. IS_VALID(MsOccurrence_C) s (occurs +⇩p var));
                     gets (λs. if MsCRefVec_C.size_C (refs_C (heap_MsOccurrence_C s (occurs +⇩p var)))
                                  < MsCRefVec_C.size_C (refs_C (heap_MsOccurrence_C s (occurs +⇩p best))) then 1 else 0) });
       best ← return (if ret ≠ 0 then var else best);
       return (best, i + 1) })
   })"

lemmas bs_fold = ms_simp_backward_subsumption_verbose'_def[folded bs_dummy_def bs_try_def bs_bbody_def, folded bs_jbody_def]


section ‹Failure outcomes (‹dfr›)›

text ‹Failure outcomes: ‹Dead›, and every typed non-stack cell outside the
  footprint at the start stays outside the solver footprint (so stack cells
  around the call can be released and ‹Dead› survives).›
definition dfr :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "dfr q s t ⟷ Dead t (bp q) ∧
     (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶
          heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q))"

lemma dfr_of_nstep:
  assumes st: "nstep q X s t" and tx: "∀a∈X. heap_typing t a = heap_typing s a" and d: "Dead t (bp q)"
  shows "dfr q s t"
  unfolding dfr_def
proof (intro conjI allI impI)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  have A: "{a} ∩ sr.ssfp t q = {} ∧ (∀x∈{a} - X. heap_typing t x = heap_typing s x)"
    using nstep_avoid[OF st, of "{a}"] a by blast
  have "heap_typing t a = heap_typing s a" using A tx by (cases "a ∈ X") auto
  then show "heap_typing t a = heap_typing s a" "a ∉ sfp t (bp q)" using A sr.sfp_ssfp[of t q] by blast+
qed (rule d)

lemma dfr_sfailed: "sfailed q ss s t ⟹ dfr q s t"
  using dfr_of_nstep[OF nstep_simp[where X="{}"]] by (auto simp: sfailed_def dest: SDead_Dead)

lemma dfr_nstep:
  assumes st: "nstep q X s t1" and tx: "∀a∈X. heap_typing t1 a = heap_typing s a" and d: "dfr q t1 t"
  shows "dfr q s t"
  unfolding dfr_def
proof (intro conjI allI impI)
  show "Dead t (bp q)" using d by (simp add: dfr_def)
  fix a assume a: "a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  have A: "{a} ∩ sr.ssfp t1 q = {} ∧ (∀x∈{a} - X. heap_typing t1 x = heap_typing s x)"
    using nstep_avoid[OF st, of "{a}"] a by blast
  have ty: "heap_typing t1 a = heap_typing s a" using A tx by (cases "a ∈ X") auto
  have "a ∉ sr.ssfp t1 q ∧ fst (heap_typing t1 a) ∧ a ∉ stack_free (heap_typing t1)"
    using A a ty stack_free_pt[of a "heap_typing t1" "heap_typing s"] by auto
  then show "heap_typing t a = heap_typing s a" "a ∉ sfp t (bp q)" using d ty by (simp_all add: dfr_def)
qed

text ‹A stack cell ‹A› acquired before (‹u› to ‹s1›) and released after
  (‹t› to ‹t'›) a failing body.›
lemma dfr_cell:
  assumes fr: "lframe A u s1" and sf: "A ⊆ stack_free (heap_typing u)" and e: "sr.ssfp s1 q = sr.ssfp u q"
    and d: "dfr q s1 t" and lr: "lframe A t t'"
    and A: "∀a∈A. a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
  shows "dfr q u t'"
  unfolding dfr_def
proof (intro conjI allI impI)
  obtain cs where r: "solver_rep t (bp q) cs" "failed cs" using d by (auto simp: dfr_def Dead_def)
  have dA: "A ∩ sfp t (bp q) = {}" using d A by (auto simp: dfr_def)
  note F = solver_rep_frame[OF r(1) lr dA]
  show "Dead t' (bp q)" using F r(2) by (auto simp: Dead_def)
  fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
  have aA: "a ∉ A" using a sf by blast
  have ty: "heap_typing s1 a = heap_typing u a" using lframe_typing_out[OF fr] aA by blast
  have "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
    using a e ty stack_free_pt[of a "heap_typing s1" "heap_typing u"] by auto
  then have "heap_typing t a = heap_typing s1 a ∧ a ∉ sfp t (bp q)" using d by (simp add: dfr_def)
  then show "heap_typing t' a = heap_typing u a" "a ∉ sfp t' (bp q)"
    using lframe_typing_out[OF lr] aA ty F by auto
qed

lemma dfr_acq:
  assumes fr: "lframe A u s1" and sf: "A ⊆ stack_free (heap_typing u)" and e: "sr.ssfp s1 q = sr.ssfp u q"
    and d: "dfr q s1 t"
  shows "dfr q u t"
  unfolding dfr_def
proof (intro conjI allI impI)
  show "Dead t (bp q)" using d by (simp add: dfr_def)
  fix a assume a: "a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
  have aA: "a ∉ A" using a sf by blast
  have ty: "heap_typing s1 a = heap_typing u a" using lframe_typing_out[OF fr] aA by blast
  have "a ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 a) ∧ a ∉ stack_free (heap_typing s1)"
    using a e ty stack_free_pt[of a "heap_typing s1" "heap_typing u"] by auto
  then show "heap_typing t a = heap_typing u a" "a ∉ sfp t (bp q)" using d ty by (simp_all add: dfr_def)
qed

section ‹Failure steps with a frame (‹fstepG›)›

text ‹A failure step with caller cells ‹X›: a simplifier step (the fresh
  blocks ‹B›) to a represented state ‹s0›, then a base step that may also
  write the cells ‹Y› (fresh blocks of the first step or caller cells) outside
  the simplifier objects of ‹s0›.  The end state need not represent the
  simplifier (it is ‹Dead› after a failure); ‹fstepG_nstep› gives the frame.›
definition fstepG :: "MsSimpSolver_C ptr ⇒ addr set ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "fstepG q X s t ⟷ (∃s0 ss0 B Y. sr.simp_rep s0 q ss0 ∧ sfresh s (sr.ssfp s q) B ∧
     lframe (sr.ssfp s q ∪ B ∪ X) s s0 ∧ sr.ssfp s0 q ⊆ sr.ssfp s q ∪ B ∧
     Y ⊆ B ∪ X ∧ sstep s0 (bp q) Y t ∧ Y ∩ sr.sofp s0 q = {} ∧
     (∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)))"

lemma fstepG_base:
  assumes r: "sr.simp_rep s0 q ss0" and n: "nstep q X s s0"
    and xl: "∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    and st: "sstep s0 (bp q) Y t" and Y: "Y ⊆ X"
  shows "fstepG q X s t"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s s0" "sr.ssfp s0 q ⊆ sr.ssfp s q ∪ B"
    using n by (auto simp: nstep_def)
  have "Y ∩ sr.sofp s0 q = {}" using Y xl sr.sofp_ssfp[of s0 q] by blast
  then show ?thesis unfolding fstepG_def using r b st Y xl by blast
qed

lemma fstepG_rep:
  "sr.simp_rep t q ss ⟹ nstep q X s t ⟹ ∀x∈X. x ∉ sr.ssfp t q ∧ fst (heap_typing t x) ∧ x ∉ stack_free (heap_typing t) ⟹
   fstepG q X s t"
  by (rule fstepG_base[where Y="{}"]) auto

lemma fstepG_nstep:
  assumes f: "fstepG q X s t"
  shows "nstep q X s t"
proof -
  obtain s0 ss0 B Y where r: "sr.simp_rep s0 q ss0" and fB: "sfresh s (sr.ssfp s q) B"
    and fr: "lframe (sr.ssfp s q ∪ B ∪ X) s s0" and sub: "sr.ssfp s0 q ⊆ sr.ssfp s q ∪ B"
    and Y: "Y ⊆ B ∪ X" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    and xl: "∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    using f unfolding fstepG_def by blast
  obtain B2 where f2: "sfresh s0 (sfp s0 (bp q)) B2" and fr2: "lframe (sfp s0 (bp q) ∪ B2 ∪ Y) s0 t"
    and sub2: "sfp t (bp q) ⊆ sfp s0 (bp q) ∪ B2"
    using st by (auto simp: sstep_def)
  note dsf = sr.simp_rep_sofp_sfp[OF r]
  have dB: "(sfp s0 (bp q) ∪ B2) ∩ sr.sofp s0 q = {}"
    by (rule frame_sfresh_disj[OF f2])
       (use dsf sr.simp_rep_typed[OF r] sr.simp_rep_stack_disj[OF r] sr.sofp_ssfp[of s0 q] in auto)
  have dc: "(sfp s0 (bp q) ∪ B2 ∪ Y) ∩ sr.scfp s0 q c = {}" for c using dB dY sr.scfp_sofp[OF r, of c] by blast
  have scb: "sr.scblk t q c = sr.scblk s0 q c" for c
    using sr.screp_frame[OF sr.simp_rep_screp[OF r] fr2 dc] by (simp add: sr.scblk_def)
  have so: "sr.sofp t q = sr.sofp s0 q" by (simp add: sr.sofp_def scb)
  have s0s: "sfp s0 (bp q) ⊆ sr.ssfp s q ∪ B" using sub sr.sfp_ssfp[of s0 q] by blast
  have o0s: "sr.sofp s0 q ⊆ sr.ssfp s q ∪ B" using sub sr.sofp_ssfp[of s0 q] by blast
  have B2X: "B2 ∩ X = {}" using f2 xl sr.sfp_ssfp[of s0 q] by (auto simp: sfresh_def)
  have fB2: "sfresh s (sr.ssfp s q) (B ∪ B2)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ B2"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ B ∪ sr.ssfp s q")
      case True then show ?thesis using fB by (auto simp: sfresh_def)
    next
      case False
      then have xB2: "x ∈ B2" and xX: "x ∉ X" using x B2X by auto
      have ty: "heap_typing s0 x = heap_typing s x" using lframe_typing_out[OF fr] False xX by blast
      have "x ∈ sfp s0 (bp q) ∨ ¬ fst (heap_typing s0 x) ∨ x ∈ stack_free (heap_typing s0)"
        using f2 xB2 by (auto simp: sfresh_def)
      then show ?thesis using s0s False ty stack_free_pt[of x "heap_typing s0" "heap_typing s"] by auto
    qed
  qed
  show ?thesis unfolding nstep_def
  proof (intro exI conjI)
    show "sfresh s (sr.ssfp s q) (B ∪ B2)" by (rule fB2)
    show "lframe (sr.ssfp s q ∪ (B ∪ B2) ∪ X) s t"
      by (rule lframe_mono[OF lframe_trans[OF fr fr2]]) (use s0s Y in blast)
    have "sfp t (bp q) ⊆ sr.ssfp s q ∪ (B ∪ B2)" using sub2 s0s by blast
    moreover have "sr.sofp t q ⊆ sr.ssfp s q ∪ (B ∪ B2)" using so o0s by blast
    ultimately show "sr.ssfp t q ⊆ sr.ssfp s q ∪ (B ∪ B2)" by (auto simp: sr.ssfp_def)
  qed
qed

lemma fstepG_pre:
  assumes n: "nstep q X s u"
    and xl: "∀x∈X. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u)"
    and f: "fstepG q X' u t"
  shows "fstepG q (X ∪ X') s t"
proof -
  obtain B1 where b1: "sfresh s (sr.ssfp s q) B1" "lframe (sr.ssfp s q ∪ B1 ∪ X) s u" "sr.ssfp u q ⊆ sr.ssfp s q ∪ B1"
    using n by (auto simp: nstep_def)
  obtain s0 ss0 B Y where r: "sr.simp_rep s0 q ss0" and fB: "sfresh u (sr.ssfp u q) B"
    and fr: "lframe (sr.ssfp u q ∪ B ∪ X') u s0" and sub: "sr.ssfp s0 q ⊆ sr.ssfp u q ∪ B"
    and Y: "Y ⊆ B ∪ X'" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    and xl': "∀x∈X'. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    using f unfolding fstepG_def by blast
  have n2: "nstep q X' u s0" unfolding nstep_def using fB fr sub by blast
  have A: "X ∩ sr.ssfp s0 q = {} ∧ (∀x∈X - X'. heap_typing s0 x = heap_typing u x)"
    by (rule nstep_avoid[OF n2 xl])
  have xl2: "∀x∈X ∪ X'. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
  proof
    fix x assume x: "x ∈ X ∪ X'"
    show "x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    proof (cases "x ∈ X'")
      case True then show ?thesis using xl' by blast
    next
      case False
      then have xX: "x ∈ X" and ty: "heap_typing s0 x = heap_typing u x" using x A by auto
      have "x ∉ stack_free (heap_typing s0)"
        using xl xX ty stack_free_pt[of x "heap_typing s0" "heap_typing u"] by auto
      then show ?thesis using xl xX A ty by auto
    qed
  qed
  have fBs: "sfresh s (sr.ssfp s q) (B1 ∪ B)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B1 ∪ B"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ B1 ∪ sr.ssfp s q")
      case True then show ?thesis using b1(1) by (auto simp: sfresh_def)
    next
      case False
      have xB: "x ∈ B" using x False by blast
      have xX: "x ∉ X" using xl fB xB by (auto simp: sfresh_def)
      have ty: "heap_typing u x = heap_typing s x" using lframe_typing_out[OF b1(2)] False xX by blast
      have "x ∈ sr.ssfp u q ∨ ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)"
        using fB xB by (auto simp: sfresh_def)
      then show ?thesis using b1(3) False ty stack_free_pt[of x "heap_typing u" "heap_typing s"] by auto
    qed
  qed
  show ?thesis unfolding fstepG_def
  proof (intro exI conjI)
    show "sr.simp_rep s0 q ss0" by (rule r)
    show "sfresh s (sr.ssfp s q) (B1 ∪ B)" by (rule fBs)
    show "lframe (sr.ssfp s q ∪ (B1 ∪ B) ∪ (X ∪ X')) s s0"
      by (rule lframe_mono[OF lframe_trans[OF b1(2) fr]]) (use b1(3) in blast)
    show "sr.ssfp s0 q ⊆ sr.ssfp s q ∪ (B1 ∪ B)" using sub b1(3) by blast
    show "Y ⊆ B1 ∪ B ∪ (X ∪ X')" using Y by blast
    show "sstep s0 (bp q) Y t" by (rule st)
    show "Y ∩ sr.sofp s0 q = {}" by (rule dY)
    show "∀x∈X ∪ X'. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)" by (rule xl2)
  qed
qed

lemma fstepG_preS:
  "nstep q X s u ⟹ ∀x∈X. x ∉ sr.ssfp u q ∧ fst (heap_typing u x) ∧ x ∉ stack_free (heap_typing u) ⟹
   fstepG q X' u t ⟹ X' ⊆ X ⟹ fstepG q X s t"
  using fstepG_pre[of q X s u X' t] by (simp add: Un_absorb2)

lemma fstepG_simp:
  "simp_step q s u ⟹ fstepG q X u t ⟹ fstepG q X s t"
  using fstepG_pre[OF nstep_simp[where X="{}"]] by fastforce

text ‹A stack cell ‹A› acquired before (‹u› to ‹s1›) and released after
  (‹t› to ‹t'›) a failing body that may write it.›
lemma fstepG_cell:
  assumes fr: "lframe A u s1" and sf: "A ⊆ stack_free (heap_typing u)" and e: "sr.ssfp s1 q = sr.ssfp u q"
    and f: "fstepG q (X ∪ A) s1 t" and d: "Dead t (bp q)" and lr: "lframe A t t'"
  shows "fstepG q X u t'"
proof -
  obtain s0 ss0 B Y where r: "sr.simp_rep s0 q ss0" and fB: "sfresh s1 (sr.ssfp s1 q) B"
    and fr1: "lframe (sr.ssfp s1 q ∪ B ∪ (X ∪ A)) s1 s0" and sub: "sr.ssfp s0 q ⊆ sr.ssfp s1 q ∪ B"
    and Y: "Y ⊆ B ∪ (X ∪ A)" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    and xl: "∀x∈X ∪ A. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    using f unfolding fstepG_def by blast
  obtain B2 where f2: "sfresh s0 (sfp s0 (bp q)) B2" and fr2: "lframe (sfp s0 (bp q) ∪ B2 ∪ Y) s0 t"
    and sub2: "sfp t (bp q) ⊆ sfp s0 (bp q) ∪ B2"
    using st by (auto simp: sstep_def)
  obtain cs where rt: "solver_rep t (bp q) cs" using d by (auto simp: Dead_def)
  have dA: "A ∩ sfp t (bp q) = {}" using sub2 xl f2 sr.sfp_ssfp[of s0 q] by (auto simp: sfresh_def)
  have F: "sfp t' (bp q) = sfp t (bp q)" using solver_rep_frame[OF rt lr dA] by simp
  have st': "sstep s0 (bp q) (Y ∪ A) t'" unfolding sstep_def
  proof (intro exI conjI)
    show "sfresh s0 (sfp s0 (bp q)) B2" by (rule f2)
    show "lframe (sfp s0 (bp q) ∪ B2 ∪ (Y ∪ A)) s0 t'" by (rule lframe_mono[OF lframe_trans[OF fr2 lr]]) blast
    show "sfp t' (bp q) ⊆ sfp s0 (bp q) ∪ B2" using F sub2 by simp
  qed
  have fBA: "sfresh u (sr.ssfp u q) (B ∪ A)" unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ A"
    show "x ∈ sr.ssfp u q ∨ ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)"
    proof (cases "x ∈ A")
      case True then show ?thesis using sf by blast
    next
      case False
      have ty: "heap_typing s1 x = heap_typing u x" using lframe_typing_out[OF fr] False by blast
      have "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
        using fB x False by (auto simp: sfresh_def)
      then show ?thesis using e ty stack_free_pt[of x "heap_typing s1" "heap_typing u"] by auto
    qed
  qed
  show ?thesis unfolding fstepG_def
  proof (intro exI conjI)
    show "sr.simp_rep s0 q ss0" by (rule r)
    show "sfresh u (sr.ssfp u q) (B ∪ A)" by (rule fBA)
    show "lframe (sr.ssfp u q ∪ (B ∪ A) ∪ X) u s0" by (rule lframe_mono[OF lframe_trans[OF fr fr1]]) (use e in blast)
    show "sr.ssfp s0 q ⊆ sr.ssfp u q ∪ (B ∪ A)" using sub e by blast
    show "Y ∪ A ⊆ B ∪ A ∪ X" using Y by blast
    show "sstep s0 (bp q) (Y ∪ A) t'" by (rule st')
    show "(Y ∪ A) ∩ sr.sofp s0 q = {}" using dY xl sr.sofp_ssfp[of s0 q] by blast
    show "∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)" using xl by blast
  qed
qed

text ‹A stack cell acquired before a failing body and not released.›
lemma fstepG_acq:
  assumes fr: "lframe A u s1" and sf: "A ⊆ stack_free (heap_typing u)" and e: "sr.ssfp s1 q = sr.ssfp u q"
    and f: "fstepG q X s1 t"
  shows "fstepG q X u t"
proof -
  obtain s0 ss0 B Y where r: "sr.simp_rep s0 q ss0" and fB: "sfresh s1 (sr.ssfp s1 q) B"
    and fr1: "lframe (sr.ssfp s1 q ∪ B ∪ X) s1 s0" and sub: "sr.ssfp s0 q ⊆ sr.ssfp s1 q ∪ B"
    and Y: "Y ⊆ B ∪ X" and st: "sstep s0 (bp q) Y t" and dY: "Y ∩ sr.sofp s0 q = {}"
    and xl: "∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)"
    using f unfolding fstepG_def by blast
  have fBA: "sfresh u (sr.ssfp u q) (B ∪ A)" unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ A"
    show "x ∈ sr.ssfp u q ∨ ¬ fst (heap_typing u x) ∨ x ∈ stack_free (heap_typing u)"
    proof (cases "x ∈ A")
      case True then show ?thesis using sf by blast
    next
      case False
      have ty: "heap_typing s1 x = heap_typing u x" using lframe_typing_out[OF fr] False by blast
      have "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
        using fB x False by (auto simp: sfresh_def)
      then show ?thesis using e ty stack_free_pt[of x "heap_typing s1" "heap_typing u"] by auto
    qed
  qed
  show ?thesis unfolding fstepG_def
  proof (intro exI conjI)
    show "sr.simp_rep s0 q ss0" by (rule r)
    show "sfresh u (sr.ssfp u q) (B ∪ A)" by (rule fBA)
    show "lframe (sr.ssfp u q ∪ (B ∪ A) ∪ X) u s0" by (rule lframe_mono[OF lframe_trans[OF fr fr1]]) (use e in blast)
    show "sr.ssfp s0 q ⊆ sr.ssfp u q ∪ (B ∪ A)" using sub e by blast
    show "Y ⊆ B ∪ A ∪ X" using Y by blast
    show "sstep s0 (bp q) Y t" by (rule st)
    show "Y ∩ sr.sofp s0 q = {}" by (rule dY)
    show "∀x∈X. x ∉ sr.ssfp s0 q ∧ fst (heap_typing s0 x) ∧ x ∉ stack_free (heap_typing s0)" by (rule xl)
  qed
qed

lemma fstepG_sfailed: "sfailed q ss s t ⟹ fstepG q {} s t"
  unfolding sfailed_def by (blast intro: fstepG_rep nstep_simp)

section ‹The interface of ‹ms_simp_strengthen_clause› (‹str_hyp›)›

text ‹The loop proof is stated for any spec of ‹ms_simp_strengthen_clause'› of
  the following shape (SR3_DESIGN.md 2(a)), proved in Simp_Strengthen(2).
  ‹okF›: the state after the caller's ‹ok := false›.  ‹pk›: the pointers the
  loop caches across the call (the arena slot array for the processed
  clause, the occurrence vector and its per-variable reference arrays) are
  unchanged.  ‹strk›: the effect of strengthening ‹r› by ‹l› (removing
  ‹lit_neg l›) visible to the loop.›

definition okF :: "sst ⇒ sst" where
  "okF S = S⦇sb := (sb S)⦇ok := False⦈⦈"

definition pk :: "MsSimpSolver_C ptr ⇒ lifted_globals ⇒ lifted_globals ⇒ bool" where
  "pk q s t ⟷ aslots t (sar (bp q)) = aslots s (sar (bp q)) ∧ odata t (socc q) = odata s (socc q) ∧
     osize t (socc q) = osize s (socc q) ∧
     (∀i<osize s (socc q). MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s (socc q) i)) =
          MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) i)))"

lemma pk_refl[simp]: "pk q s s"
  by (simp add: pk_def)

lemma pk_trans: "pk q s t ⟹ pk q t u ⟹ pk q s u"
  by (simp add: pk_def)

text ‹Simplifier fields every step of the loop keeps (for the caller's
  ‹ekeep›/‹ebase›/‹sdc›), and the bookkeeping of the unsatisfiable exit
  (relative to the state at the start of the attempt).›
definition skeep :: "sst ⇒ sst ⇒ bool" where
  "skeep ss ss' ⟷ nv (sb ss') = nv (sb ss) ∧ s_frozen ss' = s_frozen ss ∧ s_elim ss' = s_elim ss ∧
     s_use_elim ss' = s_use_elim ss ∧ s_use_simp ss' = s_use_simp ss ∧ s_use_asymm ss' = s_use_asymm ss ∧
     s_use_rcheck ss' = s_use_rcheck ss ∧ hooks (sb ss') = hooks (sb ss) ∧ cfg (sb ss') = cfg (sb ss) ∧
     dec (sb ss') = dec (sb ss) ∧ lrn (sb ss') = lrn (sb ss) ∧ tlim (sb ss') = tlim (sb ss) ∧
     asm (sb ss') = asm (sb ss)"

lemma skeep_refl[simp]: "skeep ss ss"
  by (simp add: skeep_def)

lemma skeep_trans: "skeep s1 s2 ⟹ skeep s2 s3 ⟹ skeep s1 s3"
  by (simp add: skeep_def)

definition ukeep :: "sst ⇒ sst ⇒ bool" where
  "ukeep ss ss' ⟷ skeep ss ss' ∧ s_tmpunit ss' = s_tmpunit ss ∧
     set (s_queue ss') ⊆ set (s_queue ss) ∪ Collect (slive ss)"

definition strk :: "sst ⇒ sst ⇒ 32 word ⇒ int ⇒ bool" where
  "strk ss ss' r l ⟷
     s_queue ss' = s_queue ss @ [r] ∧ s_bwd_assigns ss' = s_bwd_assigns ss ∧ s_tmpunit ss' = s_tmpunit ss ∧
     s_subsumption_lim ss' = s_subsumption_lim ss ∧ s_use_simp ss' = s_use_simp ss ∧
     map s_ref (a_slots (ar (sb ss'))) = map s_ref (a_slots (ar (sb ss))) ∧
     nv (sb ss') = nv (sb ss) ∧ lrn (sb ss') = lrn (sb ss) ∧ prefix (trail (sb ss)) (trail (sb ss')) ∧
     slits ss' < slits ss ∧
     (∀u. alive (ar (sb ss')) u ⟶ alive (ar (sb ss)) u) ∧
     (∀u. u ≠ r ⟶ alive (ar (sb ss)) u ⟶
        alive (ar (sb ss')) u ∧ slive ss' u = slive ss u ∧ c_mark (cl (sb ss') u) = c_mark (cl (sb ss) u) ∧
        mset (clits (sb ss') u) = mset (clits (sb ss) u)) ∧
     (slive ss' r ⟶ set (clits (sb ss') r) = set (clits (sb ss) r) - {lit_neg l}) ∧
     length (s_occ ss') = length (s_occ ss) ∧
     (∀v. fst (s_occ ss' ! v) = fst (s_occ ss ! v) ∨
          (v = lit_var l ∧ fst (s_occ ss' ! v) = remove1 r (fst (s_occ ss ! v)))) ∧
     skeep ss ss' ∧ (qh (sb ss) = length (trail (sb ss)) ⟶ qh (sb ss') = length (trail (sb ss')))"

definition str_hyp :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "str_hyp q L H F X Z ⟷ (∀s ss (inz::lifted_globals) B R r v D outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wfB L B H F R X Z ss ⟶ s_use_simp ss ⟶
     L = s_subsumption_lim ss ⟶ lrn (sb ss) = [] ⟶ ok (sb ss) ⟶ B ≤ length (trail (sb ss)) ⟶
     slive ss r ⟶ small L (sb ss) r ⟶ D ∈ set (scur ss) ⟶ lit_of v ∈ set D ⟶
     lit_neg (lit_of v) ∈ set (clits (sb ss) r) ⟶ set D - {lit_of v} ⊆ set (clits (sb ss) r) ⟶
     IS_VALID(8 word) s outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_strengthen_clause' q r (ms_lit_neg' v) outp ∙ s ⦃λres t. sskeep q inz t ∧
       (∀x∈ptr_span outp. heap_typing t x = heap_typing s x) ∧
       ((res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ pk q s t ∧
         ((heap_w8 t outp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' r (lit_of v))) ∨
          (heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧
             ukeep ss ss')))) ∨
        (res = Result 0 ∧ dfr q s t ∧
         (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)))⦄)"

text ‹‹str_hyp› with the failure frame: a failure is a ‹fstepG› with the
  caller cell ‹outp›.›
definition str_hypN :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "str_hypN q L H F X Z ⟷ (∀s ss (inz::lifted_globals) B R r v D outp.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wfB L B H F R X Z ss ⟶ s_use_simp ss ⟶
     L = s_subsumption_lim ss ⟶ lrn (sb ss) = [] ⟶ ok (sb ss) ⟶ B ≤ length (trail (sb ss)) ⟶
     slive ss r ⟶ small L (sb ss) r ⟶ D ∈ set (scur ss) ⟶ lit_of v ∈ set D ⟶
     lit_neg (lit_of v) ∈ set (clits (sb ss) r) ⟶ set D - {lit_of v} ⊆ set (clits (sb ss) r) ⟶
     IS_VALID(8 word) s outp ⟶ ptr_span outp ∩ sr.ssfp s q = {} ⟶
     ms_simp_strengthen_clause' q r (ms_lit_neg' v) outp ∙ s ⦃λres t. sskeep q inz t ∧
       (∀x∈ptr_span outp. heap_typing t x = heap_typing s x) ∧
       ((res = Result 1 ∧ nstep q (ptr_span outp) s t ∧ IS_VALID(8 word) t outp ∧ pk q s t ∧
         ((heap_w8 t outp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' r (lit_of v))) ∨
          (heap_w8 t outp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧
             ukeep ss ss')))) ∨
        (res = Result 0 ∧ dfr q s t ∧ fstepG q (ptr_span outp) s t ∧
         (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)))⦄)"

text ‹The failure frame of ‹ms_simp_remove_clause'› (partial, every outcome).›
definition rm_ss_hyp :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "rm_ss_hyp q L H F X Z ⟷ (∀s ss (inz::lifted_globals) B R x.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wfB L B H F R X Z ss ⟶ s_use_simp ss ⟶
     slive ss x ⟶ ms_simp_remove_clause' q x ∙ s ?⦃λres t. fstepG q {} s t⦄)"

text ‹Pointer stability of ‹ms_simp_remove_clause'› (partial correctness, to
  be fused with ‹ms_simp_remove_clause'_wfB›): it frees the clause (only the
  ‹wasted› field of the arena header changes) and touches the occurrence
  vector only through ‹n_occ›, the elimination heap and ‹smudge› (dirty flag,
  touched list).  It also keeps the typing of every typed non-stack cell
  outside the footprint, in every outcome (the failure outcome of
  ‹ms_simp_remove_clause'_spec› carries no frame).›
definition rm_pk_hyp :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "rm_pk_hyp q L H F X Z ⟷ (∀s ss (inz::lifted_globals) B R x.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wfB L B H F R X Z ss ⟶ s_use_simp ss ⟶
     slive ss x ⟶ ms_simp_remove_clause' q x ∙ s ?⦃λres t. (res = Result 1 ⟶ pk q s t) ∧
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)⦄)"

text ‹The solver footprint after ‹ms_simp_remove_clause'› avoids the typed
  non-stack cells outside the footprint before it, in every outcome
  (partial; needed for the failure outcome, which carries no frame, so that
  stack cells of the caller can be released with ‹Dead› kept).›
definition rm_fp_hyp :: "MsSimpSolver_C ptr ⇒ int ⇒ 64 word ⇒ formula ⇒ 32 word set ⇒ 32 word set ⇒ bool" where
  "rm_fp_hyp q L H F X Z ⟷ (∀s ss (inz::lifted_globals) B R x.
     sr.simp_rep s q ss ⟶ sskeep q inz s ⟶ elim_fn_distinct ⟶ simp_wfB L B H F R X Z ss ⟶ s_use_simp ss ⟶
     slive ss x ⟶ ms_simp_remove_clause' q x ∙ s ?⦃λres t.
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ a ∉ sfp t (bp q))⦄)"

text ‹The dummy-pass invariant of the occurrence-list loop survives a
  strengthening of the candidate ‹r = list ! j› by ‹l› with ‹lit_neg l = y›.›
lemma remove1_nth_drop:
  assumes "distinct xs" "j < length xs"
  shows "drop j (remove1 (xs ! j) xs) = drop (Suc j) xs"
proof -
  have "xs = take j xs @ xs ! j # drop (Suc j) xs" using assms(2) by (simp add: id_take_nth_drop)
  moreover have "xs ! j ∉ set (take j xs)" using assms by (simp add: in_set_conv_nth nth_eq_iff_index_eq)
  ultimately have "remove1 (xs ! j) xs = take j xs @ drop (Suc j) xs"
    by (metis remove1.simps(2) remove1_append)
  then show ?thesis using assms(2) by simp
qed

lemma dinv_strk:
  assumes inv: "∀w. slive ss w ∧ small L (sb ss) w ∧ y ∈ set (clits (sb ss) w) ⟶ w ∈ set (drop j xs)"
    and sk: "strk ss ss' r l" and y: "y = lit_neg l"
    and xs: "xs = fst (s_occ ss ! b)" and xs': "xs' = fst (s_occ ss' ! b)"
    and jl: "j < length xs" and rj: "xs ! j = r" and dx: "distinct xs"
    and j': "j' = (if lit_var l = b then j else Suc j)"
  shows "∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶ w ∈ set (drop j' xs')"
proof (intro allI impI)
  fix w assume w: "slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w)"
  note S = sk[unfolded strk_def]
  have wr: "w ≠ r"
  proof
    assume "w = r"
    then have "set (clits (sb ss') r) = set (clits (sb ss) r) - {lit_neg l}" using S w by blast
    then show False using w y ‹w = r› by auto
  qed
  have aw: "alive (ar (sb ss)) w" using S w by (auto simp: slive_def)
  have e: "slive ss' w = slive ss w" "mset (clits (sb ss') w) = mset (clits (sb ss) w)"
    using S wr aw by blast+
  have "set (clits (sb ss') w) = set (clits (sb ss) w)" "length (clits (sb ss') w) = length (clits (sb ss) w)"
    using e(2) by (metis set_mset_mset, metis size_mset)
  then have "slive ss w ∧ small L (sb ss) w ∧ y ∈ set (clits (sb ss) w)" using w e(1) by (simp add: small_def)
  then have wd: "w ∈ set (drop j xs)" using inv by blast
  have dS: "drop j xs = r # drop (Suc j) xs" using Cons_nth_drop_Suc[OF jl] rj by simp
  have w1: "w ∈ set (drop (Suc j) xs)" using wd wr dS by simp
  have "xs' = xs ∨ (b = lit_var l ∧ xs' = remove1 r xs)" using S xs xs' by blast
  then show "w ∈ set (drop j' xs')"
  proof
    assume "xs' = xs" then show ?thesis using w1 wd j' by auto
  next
    assume a: "b = lit_var l ∧ xs' = remove1 r xs"
    then show ?thesis using w1 j' remove1_nth_drop[OF dx jl] rj by simp
  qed
qed

section ‹The choice of ‹best› (C lines 458-464)›

lemma bs_bloop_spec:
  assumes r: "sr.simp_rep s q ss" and cr: "clause_rep s cp cv" and Ks: "c_lits cv = Ks" and kne: "Ks ≠ []"
    and kn: "length Ks < 2^31" and lo: "length (s_occ ss) = nv (sb ss)" and nv: "nv (sb ss) < 2^31"
  shows "whileLoop (λ(best, i) s. i < lsize s cp) (bs_bbody q (bp q) cp (odata s (socc q))) (-1, 0) ∙ s
     ⦃λr t. (∀b. r = Result b ⟶ t = s ∧ (∃l∈set Ks. 0 ≤ l ∧ fst b = int (lit_var l) ∧ lit_var l < length (s_occ ss))) ∧
            (∀e. r = Exn e ⟶ e = Inl 0 ∧ sfailed q ss s t)⦄"
proof -
  have ls: "unat (lsize s cp) = length Ks" using clause_cells(1)[OF cr] Ks by simp
  note OR = sr_simp_rep_occ[OF r]
  have ocap: "length (s_occ ss) ≤ ocap s (socc q)" by (rule occ_rep_cap[OF OR])
  have osz: "osize s (socc q) = length (s_occ ss)" using occ_rep_len[OF OR] by simp
  have OV: "⋀v. v < length (s_occ ss) ⟹ IS_VALID(MsOccurrence_C) s (odata s (socc q) +⇩p int v)"
    using occ_cell_valid[OF OR] ocap by simp
  define BI where "BI b u ⟷ u = s ∧ unat (snd b) ≤ length Ks ∧
      ((snd b = 0 ∧ fst b = -1) ∨ (∃l∈set Ks. 0 ≤ l ∧ fst b = int (lit_var l) ∧ lit_var l < length (s_occ ss)))"
    for b :: "int × 64 word" and u
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where R="measure (λ(b, u). length Ks - unat (snd b))" and
            I="λr u. (∀b. r = Result b ⟶ BI b u) ∧ (∀e. r = Exn e ⟶ e = Inl 0 ∧ sfailed q ss s u)"])
    subgoal by simp
    subgoal by (simp add: BI_def)
    subgoal premises E for b u
    proof -
      have bi: "BI b u" using E(2) by simp
      have ie: "unat (snd b) = length Ks" using E(1) bi ls by (cases b) (simp add: BI_def word_less_nat_alt)
      then have "snd b ≠ 0" using kne by auto
      then show ?thesis using bi by (auto simp: BI_def)
    qed
    subgoal by simp
    subgoal premises B for b u
    proof -
      obtain best i where b: "b = (best, i)" by (cases b)
      have bi: "BI (best, i) u" using B(2) b by simp
      have u: "u = s" using bi by (simp add: BI_def)
      have ilt: "unat i < length Ks" using B(1) b u ls by (simp add: word_less_nat_alt)
      define l where "l = Ks ! unat i"
      have lK: "l ∈ set Ks" using ilt by (simp add: l_def)
      note CR = clause_cell_read[OF cr, of i, unfolded Ks, OF ilt, folded l_def]
      have lb: "l < 2^31" "- (2^31) ≤ l" using CR sint_lt[of "heap_w32 s _"] sint_ge[of "heap_w32 s _"] by auto
      have sdv: "0 ≤ l ⟹ l sdiv 2 = int (lit_var l)" by (simp add: sdiv2_nonneg lit_var_def)
      have sdb: "- 2147483648 ≤ l sdiv 2" "l sdiv 2 ≤ 2147483647"
        using lb by (auto simp: sdiv_int_def sgn_if)
      have lvb: "0 ≤ l ⟹ lit_var l < 2147483648" using lb by (simp add: lit_var_def)
      have ex: "0 ≤ l ⟹ lit_var l < nv (sb ss) ⟹ ∃la∈set Ks. 0 ≤ la ∧ lit_var l = lit_var la ∧ lit_var la < nv (sb ss)"
        using lK by blast
      have i1: "unat (i + 1) = Suc (unat i)" by (rule unat_Suc2) (use ilt kn in ‹auto simp: unat_minus_one_word›)
      show ?thesis
        unfolding b u bs_bbody_def prod.case
        supply CR[THEN conjunct1, simp] CR[THEN conjunct2, THEN conjunct1, simp]
          simp_var'_vcg[OF r, runs_to_vcg] solver_fail'_sfailed_vcg[OF r, runs_to_vcg]
        apply runs_to_vcg
        apply (all ‹(rule solver_fail'_sfailed_vcg, assumption, runs_to_vcg)?›)
        apply (all ‹(rule solver_fail'_sfailed_vcg[OF r], runs_to_vcg)?›)
        using lb ilt i1 lK bi OV sdv lo nv kn sr.simp_rep_valid[OF r] sdb lvb ex
        apply (auto simp: BI_def sfailed_def svar_ok_def INT_MAX_def Suc_le_eq dest: SDead_Dead)
        apply (all ‹rule solver_fail'_sfailed_vcg, assumption›)
        apply (auto simp: sfailed_def dest: SDead_Dead intro: simp_step_trans)
        done
    qed
    done
qed

section ‹Frames: ‹nstep› composition and stack cells›

lemma nstep_trans:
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

text ‹A stack cell around a body that is an ‹nstep› with the cell in its
  write set and keeps the cell's typing (pattern of ‹SInput.slot_wrap›, for
  any cell type).›
lemma cell_wrapN:
  fixes ptr :: "'a::mem_type ptr"
  assumes r0: "sr.simp_rep s q ss0"
    and sfr: "ptr_span ptr ⊆ stack_free (heap_typing s)"
    and fr1: "lframe (ptr_span ptr) s s1" and rv1: "root_ptr_valid (heap_typing s1) ptr"
    and nsb: "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
    and st: "nstep q (ptr_span ptr ∪ OX) s1 u"
    and ru: "sr.simp_rep u q ssu"
    and lr: "lframe (ptr_span ptr) u u'"
  shows "nstep q OX s u' ∧ sr.simp_rep u' q ssu ∧ sr.ssfp u' q = sr.ssfp u q"
proof -
  have dss: "ptr_span ptr ∩ sr.ssfp s q = {}" using sr.simp_rep_stack_disj[OF r0] sfr by blast
  have e1: "sr.ssfp s1 q = sr.ssfp s q" using sr.simp_rep_frame[OF r0 fr1] dss by blast
  obtain B where b: "sfresh s1 (sr.ssfp s1 q) B" "lframe (sr.ssfp s1 q ∪ B ∪ (ptr_span ptr ∪ OX)) s1 u"
      "sr.ssfp u q ⊆ sr.ssfp s1 q ∪ B"
    using st by (auto simp: nstep_def)
  have y1: "∀x∈ptr_span ptr. x ∉ sr.ssfp s1 q ∧ fst (heap_typing s1 x) ∧ x ∉ stack_free (heap_typing s1)"
    using e1 dss root_ptr_valid_typed[OF rv1] root_valid_not_stack_free[OF rv1 nsb] by blast
  have du: "ptr_span ptr ∩ sr.ssfp u q = {}" using nstep_avoid[OF st y1] by blast
  have ru': "sr.simp_rep u' q ssu ∧ sr.ssfp u' q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF ru lr]) (use du in blast)
  have sf: "sfresh s (sr.ssfp s q) (B ∪ ptr_span ptr)"
    unfolding sfresh_def
  proof
    fix x assume x: "x ∈ B ∪ ptr_span ptr"
    show "x ∈ sr.ssfp s q ∨ ¬ fst (heap_typing s x) ∨ x ∈ stack_free (heap_typing s)"
    proof (cases "x ∈ ptr_span ptr")
      case True then show ?thesis using sfr by blast
    next
      case False
      then have xB: "x ∈ B" and ty: "heap_typing s1 x = heap_typing s x" using x lframe_typing_out[OF fr1] by auto
      have "x ∈ sr.ssfp s1 q ∨ ¬ fst (heap_typing s1 x) ∨ x ∈ stack_free (heap_typing s1)"
        using b(1) xB by (auto simp: sfresh_def)
      then show ?thesis
      proof (elim disjE)
        assume "x ∈ sr.ssfp s1 q" then show ?thesis using e1 by simp
      next
        assume "¬ fst (heap_typing s1 x)" then show ?thesis using ty by simp
      next
        assume "x ∈ stack_free (heap_typing s1)"
        then show ?thesis using stack_free_pt[of x "heap_typing s1" "heap_typing s"] ty by simp
      qed
    qed
  qed
  have fr: "lframe (sr.ssfp s q ∪ (B ∪ ptr_span ptr) ∪ OX) s u'"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 b(2)] lr]]) (use e1 in blast)
  have "nstep q OX s u'" unfolding nstep_def using sf fr b(3) e1 ru' by blast
  then show ?thesis using ru' by blast
qed

text ‹‹MsLit_C› stack cells (copies of Search.thy's, which is not an ancestor).›
lemma lit_stack_acquireS:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
  shows "lframe (ptr_span p) s (heap_MsLit_C.stack_ptr_acquire 1 vs p d s) ∧
         heap_typing (heap_MsLit_C.stack_ptr_acquire 1 vs p d s) = d"
proof -
  note f = stack_alloc_facts[OF al]
  have "lframe (ptr_span p) s (s⦇heap_typing := d⦈)" by (rule lframe_typing_upd[OF f(1)])
  moreover have "lframe (ptr_span p) (s⦇heap_typing := d⦈) (heap_MsLit_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
  ultimately have "lframe (ptr_span p) s (heap_MsLit_C_update (λh. h(p := vs ! 0)) (s⦇heap_typing := d⦈))"
    using lframe_trans by fastforce
  then show ?thesis by (simp add: heap_MsLit_C.stack_ptr_acquire_def)
qed

lemma lit_stack_release_localS:
  assumes al: "(p, d) ∈ stack_allocs 1 S TYPE(MsLit_C) (heap_typing s)"
  assumes ty: "∀x∈ptr_span p. heap_typing u x = d x"
  shows "lframe (ptr_span p) u (heap_MsLit_C.stack_ptr_release 1 p u)"
proof -
  note f = stack_alloc_facts[OF al]
  let ?u' = "heap_MsLit_C_update (λh. h(p := ZERO(MsLit_C))) u"
  have f1: "lframe (ptr_span p) u ?u'"
    unfolding lframe_def heaps_agree_def using ptr_span_disj_neq[of _ p] by auto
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
      have pr: "valid_root_footprint (heap_typing u) (ptr_val p) (typ_uinfo_t TYPE(MsLit_C))"
        using rv by (simp add: root_ptr_valid_def)
      have "¬ disjnt {a ..+ size_td r} {ptr_val p ..+ size_td (typ_uinfo_t TYPE(MsLit_C))}"
        using x(1) xp by (auto simp: disjnt_def size_of_tag)
      then have "a = ptr_val p ∧ r = typ_uinfo_t TYPE(MsLit_C)"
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
    from this[of "stack_releases 1 p" ?u'] show ?thesis by simp
  qed
  have e2: "heap_MsLit_C.stack_ptr_release 1 p u = heap_typing_update (stack_releases 1 p) ?u'"
    by (simp add: heap_MsLit_C.stack_ptr_release_def)
  show ?thesis unfolding e2 e1 by (rule L)
qed

section ‹One subsumption attempt (‹bs_try›)›

lemma aclause_cxtra:
  assumes aw: "arena_wf' A" and ra: "r ∈ arefs A" and xf: "a_xfield A" and nl: "¬ c_learnt (aclause A r)"
  shows "c_xtra (aclause A r)"
    "(∀l∈set (c_lits (aclause A r)). 0 ≤ l) ⟹ c_absw (aclause A r) = clause_abstraction (c_lits (aclause A r))"
proof -
  have m: "a_slots A ! aidx A r ∈ set (a_slots A)" using aidx_props_w2(1)[OF aw ra] by simp
  show "c_xtra (aclause A r)" using aw m xf by (auto simp: arena_wf'_def aclause_def)
  then show "(∀l∈set (c_lits (aclause A r)). 0 ≤ l) ⟹ c_absw (aclause A r) = clause_abstraction (c_lits (aclause A r))"
    using aw m nl by (auto simp: arena_wf'_def aclause_def)
qed

text ‹The effect of a removal as ‹ms_simp_remove_clause'_wfB› returns it.›
definition rmk :: "sst ⇒ sst ⇒ 32 word ⇒ bool" where
  "rmk ss ss' x ⟷ (∃ss1. rml (clits (sb ss) x) (nv (sb ss)) ss ss1 ∧ ss' = ss1⦇sb := remove_eff (sb ss) x⦈)"

corollary ms_simp_remove_clause'_pk:
  fixes inz :: lifted_globals
  assumes RH: "rm_pk_hyp q L H F X Z" and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and r: "sr.simp_rep s q ss" and k: "sskeep q inz s" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
    and sub: "∃D. (D ∈ set (map (clits (sb ss)) (filter (λu. slive ss u ∧ u ≠ x) (cls (sb ss)))) ∨
                   D ∈ set (units (root (α (sb ss))))) ∧ set D ⊆ set (clits (sb ss) x)"
  shows "ms_simp_remove_clause' q x ∙ s ⦃λres t. sskeep q inz t ∧
     (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶
          heap_typing t a = heap_typing s a ∧ a ∉ sfp t (bp q)) ∧
     ((res = Result 1 ∧ simp_step q s t ∧ pk q s t ∧
      (∃ss'. rmk ss ss' x ∧ sr.simp_rep t q ss' ∧ simp_wfB L B H F (insert x R) X Z ss' ∧ slits ss' < slits ss)) ∨
     (res = Result 0 ∧ Dead t (bp q) ∧ fstepG q {} s t))⦄"
proof -
  have P: "ms_simp_remove_clause' q x ∙ s ?⦃λres t. (res = Result 1 ⟶ pk q s t) ∧
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ heap_typing t a = heap_typing s a)⦄"
    using RH r k ed w us xl unfolding rm_pk_hyp_def by blast
  have P2: "ms_simp_remove_clause' q x ∙ s ?⦃λres t.
       (∀a. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s) ⟶ a ∉ sfp t (bp q))⦄"
    using RF r k ed w us xl unfolding rm_fp_hyp_def by blast
  have P3: "ms_simp_remove_clause' q x ∙ s ?⦃λres t. fstepG q {} s t⦄"
    using RS r k ed w us xl unfolding rm_ss_hyp_def by blast
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF runs_to_partial_conj[OF runs_to_partial_conj[OF P P2] P3]
          ms_simp_remove_clause'_wfB[OF r k ed w us xl sub]]])
       (auto simp: rmk_def)
qed

text ‹The subsumption test inside the loop: both clauses are original
  clauses with the extra field, so the C function returns 1 and the result
  is ‹subsumes_spec›.›
lemma bs_subsumes:
  fixes inz :: lifted_globals
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
    and ca: "c ∈ arefs (ar (sb ss))" and cnl: "¬ c_learnt (cl (sb ss) c)" and cok: "cl_ok (clits (sb ss) c)"
    and xl: "slive ss x"
    and rpv: "IS_VALID(MsLit_C) u rp"
  shows "ms_clause_subsumes' (cpt u (sar (bp q)) (ar (sb ss)) c) (cpt u (sar (bp q)) (ar (sb ss)) x) rp ∙ u
     ⦃λres t. res = Result 1 ∧ sskeep q inz t ∧
        (∃v. t = heap_MsLit_C_update (λh. h(rp := v)) u ∧ lit_of v = subsumes_spec (clits (sb ss) c) (clits (sb ss) x))⦄"
proof -
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have AR: "arena_rep u (sar (bp q)) (ar (sb ss))" by (rule solver_rep_arena[OF sr.simp_rep_base[OF r]])
  have xa: "x ∈ arefs (ar (sb ss))" by (rule swfB_live(3)[OF W(1) xR])
  have xf: "a_xfield (ar (sb ss))"
    using simp_wfD(5)[OF simp_wf_occD(1)[OF simp_wf_fullD(1)[OF W(2)]]] us by (simp add: qh0_def)
  have xnl: "¬ c_learnt (cl (sb ss) x)" using swfBD(6)[OF W(1)] xR unfolding SW5_def by blast
  have xok: "cl_ok (clits (sb ss) x)"
    using swfB_live(5,6)[OF W(1) xR] by (auto simp: cl_ok_def valid_lit_def)
  have cx: "c_xtra (cl (sb ss) c)" "c_xtra (cl (sb ss) x)"
    using aclause_cxtra(1)[OF aw ca xf] aclause_cxtra(1)[OF aw xa xf] cnl xnl by (simp_all add: cl_def)
  have ab: "c_absw (cl (sb ss) c) = clause_abstraction (clits (sb ss) c)"
    "c_absw (cl (sb ss) x) = clause_abstraction (clits (sb ss) x)"
    using aclause_cxtra(2)[OF aw ca xf] aclause_cxtra(2)[OF aw xa xf] cnl xnl cok xok
    by (auto simp: cl_def clits_def cl_ok_def)
  have rs: "subsumes_res (clits (sb ss) c) (clits (sb ss) x) (c_absw (cl (sb ss) c)) (c_absw (cl (sb ss) x)) =
            subsumes_spec (clits (sb ss) c) (clits (sb ss) x)"
    using subsumes_res_spec cok xok ab by metis
  have c1: "clause_rep u (cpt u (sar (bp q)) (ar (sb ss)) c) (cl (sb ss) c)"
    using arena_rep_cpt_w2(1)[OF AR aw ca] by (simp add: cl_def)
  have c2: "clause_rep u (cpt u (sar (bp q)) (ar (sb ss)) x) (cl (sb ss) x)"
    using arena_rep_cpt_w2(1)[OF AR aw xa] by (simp add: cl_def)
  show ?thesis
    apply (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF ms_clause_subsumes'_sk[OF k]
            ms_clause_subsumes'_spec[OF c1 c2 rpv]]])
    using cnl xnl cx rs by (auto simp: clits_def)
qed

lemma pk_frame:
  assumes r: "sr.simp_rep s q ss" and fr: "lframe A s t" and d: "A ∩ sr.ssfp s q = {}"
  shows "pk q s t"
proof -
  have qA: "ptr_span q ∩ A = {}" using d sr.span_ssfp[of q s] by blast
  have aA: "ptr_span (sar (bp q)) ∩ A = {}" using qA sar_span[of "bp q"] bp_span_sub[of q] by blast
  have aa: "aslots t (sar (bp q)) = aslots s (sar (bp q))" using heap_MsArena_C_lframe[OF fr aA] by simp
  note OR = sr_simp_rep_occ[OF r]
  have of: "occ_fp s (socc q) ⊆ sr.ssfp s q" using sr.scfp_sofp[OF r, of SOcc] sr.sofp_ssfp[of s q] by simp
  obtain Ls where ls: "occv.rep s (socc q) Ls" "length Ls = length (s_occ ss)" using occ_rep_occv[OF OR] by blast
  have d0: "A ∩ occv.fp s (socc q) = {}" using d of occ_fp_occv[of s "socc q"] by blast
  note wf = occv.rep_frame[OF ls(1) fr d0]
  have e: "odata t (socc q) = odata s (socc q)" "osize t (socc q) = osize s (socc q)" using wf by simp_all
  have c: "∀i<osize s (socc q). MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s (socc q) i)) =
                                MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) i))"
  proof (intro allI impI)
    fix i assume i: "i < osize s (socc q)"
    have il: "i < length (s_occ ss)" using i occ_rep_len[OF OR] by simp
    have ic: "i < ocap s (socc q)" using il occ_rep_cap[OF OR] by simp
    have cr: "cref.rep s (oref s (socc q) i) (fst (s_occ ss ! i))" by (rule occ_rep_entry[OF OR il])
    have b1: "cref.blk s (oref s (socc q) i) ⊆ occ_fp s (socc q)" using i by (auto simp: occ_fp_def)
    have b2: "ptr_span (oref s (socc q) i) ⊆ occ_fp s (socc q)"
      using oref_span_blk[OF ic] occ_fp_occv[of s "socc q"] by (auto simp: occv.fp_def)
    have "A ∩ cref.fp s (oref s (socc q) i) = {}" using b1 b2 of d by (auto simp: cref.fp_def)
    then show "MsCRefVec_C.data_C (heap_MsCRefVec_C t (oref s (socc q) i)) =
               MsCRefVec_C.data_C (heap_MsCRefVec_C s (oref s (socc q) i))"
      using cref.rep_frame[OF cr fr] by simp
  qed
  show ?thesis using aa e c by (simp add: pk_def)
qed

text ‹The strengthening branch of ‹bs_try› (its stack cell ‹consistent›).›
definition bs_str :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ 32 word ptr ⇒ 64 word ⇒ int ⇒ int ⇒ MsLit_C ptr ⇒
    ((8 word + 'a) + 'b, int × 8 word, lifted_globals) exn_monad" where
  "bs_str solver out refs j best deleted_literals result⇩p ≡
     heap_w8.guard_with_fresh_stack_ptr 1 (λta. UNIV)
                 (λconsistent⇩p. do {
                     p ← gets (λs. heap_MsLit_C s result⇩p);
                     ret'struct_MsLit_C'1 ← return (ms_lit_neg' p);
                     reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
                     ret'_Bool'1 ← liftE (ms_simp_strengthen_clause' solver reference ret'struct_MsLit_C'1 consistent⇩p);
                     when (ret'_Bool'1 = 0) (throw (Inl (Inl 0)));
                     guard (λs. IS_VALID(8 word) s consistent⇩p);
                     condition (λs. heap_w8 s consistent⇩p = 0)
                       (do { guard (λs. IS_VALID(8 word) s out); modify (heap_w8_update (λh. h(out := 0))); throw (Inl (Inl 1)) })
                       skip;
                     liftE (do { guard (λs. IS_VALID(MsLit_C) s result⇩p);
                                 guard (λs. - INT_MAX - 1 ≤ lit_of (heap_MsLit_C s result⇩p) sdiv 2);
                                 guard (λs. lit_of (heap_MsLit_C s result⇩p) sdiv 2 ≤ INT_MAX);
                                 repeat ← gets (λs. sint (x_C (heap_MsLit_C s result⇩p) sdiv 2) = best);
                                 return (deleted_literals + 1, if repeat then 1 else 0) })
                   })"


text ‹Typed, non-stack cells outside the footprint keep their typing and
  contents across an ‹nstep› that does not name them.›
lemma nstep_out:
  assumes st: "nstep q X s t" and y: "∀a∈Y. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
    and yx: "Y ∩ X = {}"
  shows "∃A. lframe A s t ∧ A ∩ Y = {}"
proof -
  obtain B where b: "sfresh s (sr.ssfp s q) B" "lframe (sr.ssfp s q ∪ B ∪ X) s t"
    using st by (auto simp: nstep_def)
  have "Y ∩ B = {}" using b(1) y by (auto simp: sfresh_def)
  then show ?thesis using b(2) y yx by blast
qed

lemma lframe_w8: "lframe A s t ⟹ ptr_span p ∩ A = {} ⟹ heap_w8 t p = heap_w8 s p"
  and lframe_w32: "lframe A s t ⟹ ptr_span p' ∩ A = {} ⟹ heap_w32 t p' = heap_w32 s p'"
  and lframe_lit: "lframe A s t ⟹ ptr_span p'' ∩ A = {} ⟹ heap_MsLit_C t p'' = heap_MsLit_C s p''"
  by (simp_all add: lframe_def heaps_agree_def)

lemma root_cell_ok:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid (heap_typing s) p" "typ_uinfo_t TYPE('a) ≠ typ_uinfo_t TYPE(stack_byte)"
  shows "∀a∈ptr_span p. fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  using root_ptr_valid_typed[OF assms(1)] root_valid_not_stack_free[OF assms] by blast

lemma sint_sdiv2: "sint (w sdiv (2::32 signed word)) = sint w sdiv 2"
proof -
  have b: "- (2^31) ≤ sint w" "sint w < 2^31" using sint_ge[of w] sint_lt[of w] by simp_all
  have r: "- (2^31) ≤ sint w sdiv 2 ∧ sint w sdiv 2 < 2^31" using b by (auto simp: sdiv_int_def sgn_if)
  show ?thesis
    by (simp add: sdiv_word_def) (use r sint_word_of_int_32 in blast)
qed

text ‹The ‹consistent› cell of ‹bs_str›: from an ‹nstep› naming the cell
  (possibly followed by the write ‹*out = false›) to an ‹nstep› naming the
  caller cells ‹rp›, ‹out›.›
lemma w8_cellS:
  fixes inz :: lifted_globals and rp :: "MsLit_C ptr"
  assumes al: "(cp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)"
    and r: "sr.simp_rep u q ss" and k: "sskeep q inz u"
    and rpv: "root_ptr_valid (heap_typing u) rp" "ptr_span rp ∩ sr.ssfp u q = {}"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and st: "nstep q (ptr_span cp) (heap_w8.stack_ptr_acquire 1 vs cp d u) t0"
    and ty: "∀x∈ptr_span cp. heap_typing t0 x = heap_typing (heap_w8.stack_ptr_acquire 1 vs cp d u) x"
    and kt: "sskeep q inz t0" and rt0: "sr.simp_rep t0 q ss0"
    and tt: "t = t0 ∨ t = heap_w8_update (λh. h(out := 0)) t0"
  shows "sskeep q inz (heap_w8.stack_ptr_release 1 cp t) ∧
     nstep q (ptr_span rp ∪ ptr_span out) u (heap_w8.stack_ptr_release 1 cp t) ∧
     (∀a∈ptr_span rp ∪ ptr_span out. heap_typing (heap_w8.stack_ptr_release 1 cp t) a = heap_typing u a) ∧
     (∃A. lframe A u (heap_w8.stack_ptr_acquire 1 vs cp d u) ∧ lframe A t (heap_w8.stack_ptr_release 1 cp t) ∧
         A ∩ (ptr_span rp ∪ ptr_span out) = {} ∧ A ∩ sr.ssfp u q = {} ∧ A ∩ sr.ssfp t q = {} ∧
         ptr_span (out::8 word ptr) ∩ sr.ssfp t q = {} ∧ (∀ss'. sr.simp_rep t q ss' ⟶ sr.simp_rep (heap_w8.stack_ptr_release 1 cp t) q ss'))"
proof -
  let ?s1 = "heap_w8.stack_ptr_acquire 1 vs cp d u" and ?S = "ptr_span cp" and ?Y = "ptr_span rp ∪ ptr_span out"
  let ?u = "heap_w8.stack_ptr_release 1 cp t"
  note sfa = stack_alloc_facts[OF al]
  note AQ = w8_stack_acquire[OF al, of vs]
  have fr1: "lframe ?S u ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
  have dss: "?S ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
  have e1: "sr.ssfp ?s1 q = sr.ssfp u q" using sr.simp_rep_frame[OF r fr1] dss by blast
  have yu: "∀a∈?Y. fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
  proof -
    have "typ_uinfo_t TYPE(MsLit_C) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)"
      by simp_all
    then show ?thesis using root_cell_ok[OF rpv(1)] root_cell_ok[OF ov(1)] by blast
  qed
  have ys: "?Y ∩ ?S = {}" using yu sfa(2) by blast
  have ty1Y: "∀a∈?Y. heap_typing ?s1 a = heap_typing u a" using lframe_typing_out[OF fr1] ys by blast
  have y1: "∀a∈?Y. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
  proof (intro ballI conjI)
    fix a assume a: "a ∈ ?Y"
    show "a ∉ sr.ssfp ?s1 q" using a e1 rpv(2) ov(2) by blast
    show "fst (heap_typing ?s1 a)" using a yu ty1Y by simp
    show "a ∉ stack_free (heap_typing ?s1)" using a yu ty1Y stack_free_pt[of a "heap_typing ?s1" "heap_typing u"] by auto
  qed
  have rv1: "root_ptr_valid (heap_typing ?s1) cp" using sfa(3) ty1 by simp
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have c1: "∀a∈?S. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
    using root_cell_ok[OF rv1 nsb] dss e1 by blast
  have AV: "?Y ∩ sr.ssfp t0 q = {} ∧ (∀a∈?Y - ?S. heap_typing t0 a = heap_typing ?s1 a)" by (rule nstep_avoid[OF st y1])
  have AC: "?S ∩ sr.ssfp t0 q = {}" using nstep_avoid[OF st c1] by blast
  have tyY0: "∀a∈?Y. heap_typing t0 a = heap_typing u a" using AV ty1Y ys by auto
  have st0: "nstep q (?S ∪ ?Y) ?s1 t0" by (rule nstep_mono[OF st]) blast
  have frt: "lframe (ptr_span out) t0 t ∧ heap_typing t = heap_typing t0 ∧ sr.ssfp t q = sr.ssfp t0 q"
  proof (cases "t = t0")
    case True then show ?thesis by (simp add: lframe_refl)
  next
    case False
    then have t: "t = heap_w8_update (λh. h(out := 0)) t0" using tt by blast
    have l: "lframe (ptr_span out) t0 t" unfolding t by (rule lframe_heap_w8_upd0) simp
    have "sr.ssfp t q = sr.ssfp t0 q" using sr.simp_rep_frame[OF rt0 l] AV by blast
    then show ?thesis using l t by simp
  qed
  have stt: "nstep q (?S ∪ ?Y) ?s1 t" by (rule nstep_lframe[OF st0 conjunct1[OF frt]]) (use frt in auto)
  have tyS: "∀x∈?S. heap_typing t x = d x" using ty frt ty1 by simp
  have lr: "lframe ?S t ?u" by (rule w8_stack_release_local[OF al tyS])
  have kt': "sskeep q inz t" using kt tt by (auto simp: sk_upd)
  have ku: "sskeep q inz ?u" by (rule sk_rel_w8[OF al kt' k])
  have dS: "?S ∩ sr.ssfp t q = {}" using AC frt by simp
  have rt: "sr.simp_rep t q ss0" using sr.simp_rep_frame[OF rt0 conjunct1[OF frt]] AV by blast
  have W: "nstep q ?Y u ?u" using cell_wrapN[OF r sfa(2) fr1 rv1 nsb stt rt lr] by blast
  have tyu: "∀a∈?Y. heap_typing ?u a = heap_typing u a"
  proof
    fix a assume a: "a ∈ ?Y"
    then have "a ∉ ?S" using ys by blast
    then show "heap_typing ?u a = heap_typing u a" using lframe_typing_out[OF lr, of a] frt tyY0 a by simp
  qed
  have rr: "∀ss'. sr.simp_rep t q ss' ⟶ sr.simp_rep ?u q ss'"
    using sr.simp_rep_frame[OF _ lr] dS by blast
  show ?thesis
    using ku W tyu fr1 lr ys dss dS rr AV frt by blast
qed

lemma bs_str_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z"
    and xl: "slive ss x" and xs: "small L (sb ss) x" and Dc: "D ∈ set (scur ss)"
    and sst: "sstr D (clits (sb ss) x) (lit_of v)" and l0: "0 ≤ lit_of v"
    and rb: "rb = (if int (lit_var (lit_of v)) = best then 1 else 0)"
    and rj: "heap_w32 u (refs +⇩p uint j) = x" and rv: "heap_MsLit_C u rp = v"
    and rpv: "root_ptr_valid (heap_typing u) rp" "ptr_span rp ∩ sr.ssfp u q = {}"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
  shows "bs_str q out refs j best del rp ∙ u ⦃λres t. sskeep q inz t ∧
     (∀a∈ptr_span rp ∪ ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃ss' R'. res = Result (del + 1, rb) ∧
         nstep q (ptr_span rp ∪ ptr_span out) u t ∧ heap_MsLit_C t rp = v ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
         R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ strk ss ss' x (lit_of v)) ∨
      (res = Exn (Inl (Inl 1)) ∧ nstep q (ptr_span rp ∪ ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl (Inl 0)) ∧ dfr q u t ∧ fstepG q (ptr_span rp ∪ ptr_span out) u t))⦄"
  unfolding bs_str_def
  apply (rule w8.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d cp vs
  proof -
    have al: "(cp, d) ∈ stack_allocs 1 𝒮 TYPE(8 word) (heap_typing u)" using PA by simp
    let ?s1 = "heap_w8.stack_ptr_acquire 1 vs cp d u"
    note sfa = stack_alloc_facts[OF al]
    note AQ = w8_stack_acquire[OF al, of vs]
    have fr1: "lframe (ptr_span cp) u ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
    have dss: "ptr_span cp ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
    have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
    have k1: "sskeep q inz ?s1" by (rule sk_acq_w8[OF k al])
    have rv1: "root_ptr_valid (heap_typing ?s1) cp" using sfa(3) ty1 by simp
    have v1: "IS_VALID(8 word) ?s1 cp" by (rule core.root_ptr_valid_ptr_valid[OF rv1])
    have hv1: "heap_MsLit_C ?s1 rp = v" "heap_w32 ?s1 (refs +⇩p uint j) = x"
      using rv rj by (simp_all add: heap_w8.stack_ptr_acquire_def)
    have cpd: "ptr_span cp ∩ sr.ssfp ?s1 q = {}" using dss R1 by simp
    have st: "lit_of v ∈ set D" "lit_neg (lit_of v) ∈ set (clits (sb ss) x)" "set D - {lit_of v} ⊆ set (clits (sb ss) x)"
      using sst by (simp_all add: sstr_def)
    have SHI: "ms_simp_strengthen_clause' q x (ms_lit_neg' v) cp ∙ ?s1 ⦃λres t. sskeep q inz t ∧
       (∀a∈ptr_span cp. heap_typing t a = heap_typing ?s1 a) ∧
       ((res = Result 1 ∧ nstep q (ptr_span cp) ?s1 t ∧ IS_VALID(8 word) t cp ∧ pk q ?s1 t ∧
         ((heap_w8 t cp ≠ 0 ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧
                                         ok (sb ss') ∧ strk ss ss' x (lit_of v))) ∨
          (heap_w8 t cp = 0 ∧ ¬ satisfiable F ∧ (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')))) ∨
        (res = Result 0 ∧ dfr q ?s1 t ∧ fstepG q (ptr_span cp) ?s1 t ∧
         (∀a. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1) ⟶ heap_typing t a = heap_typing ?s1 a)))⦄"
      using SH[unfolded str_hypN_def, rule_format, OF R1[THEN conjunct1] k1 ed w us Ld ln okc bt xl xs Dc st v1 cpd] .
    have hv1': "heap_MsLit_C (heap_w8.stack_ptr_acquire (Suc 0) vs cp d u) rp = v"
      "heap_w32 (heap_w8.stack_ptr_acquire (Suc 0) vs cp d u) (refs +⇩p uint j) = x" using hv1 by simp_all
    have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(MsLit_C) ≠ typ_uinfo_t TYPE(stack_byte)"
      by simp_all
    have yu: "∀a∈ptr_span rp ∪ ptr_span out. fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      using root_cell_ok[OF rpv(1) nsb(2)] root_cell_ok[OF ov(1) nsb(1)] by blast
    have ys: "(ptr_span rp ∪ ptr_span out) ∩ ptr_span cp = {}" using yu sfa(2) by blast
    have ty1Y: "∀a∈ptr_span rp ∪ ptr_span out. heap_typing ?s1 a = heap_typing u a"
      using lframe_typing_out[OF fr1] ys by blast
    have y1: "∀a∈ptr_span rp ∪ ptr_span out. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
    proof (intro ballI conjI)
      fix a assume a: "a ∈ ptr_span rp ∪ ptr_span out"
      show "a ∉ sr.ssfp ?s1 q" using a R1 rpv(2) ov(2) by auto
      show "fst (heap_typing ?s1 a)" using a yu ty1Y by simp
      show "a ∉ stack_free (heap_typing ?s1)" using a yu ty1Y stack_free_pt[of a "heap_typing ?s1" "heap_typing u"] by auto
    qed
    have c1: "∀a∈ptr_span cp. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
      using root_cell_ok[OF rv1 nsb(1)] cpd by blast
    have G: "heap_MsLit_C t rp = v ∧ IS_VALID(MsLit_C) t rp ∧ IS_VALID(8 word) t out ∧ ptr_span cp ∩ sr.ssfp t q = {} ∧
             (∀a∈ptr_span rp ∪ ptr_span out. heap_typing t a = heap_typing u a) ∧
             (ptr_span rp ∪ ptr_span out) ∩ sr.ssfp t q = {}"
      if st: "nstep q (ptr_span cp) ?s1 t" for t
    proof -
      have AV: "(ptr_span rp ∪ ptr_span out) ∩ sr.ssfp t q = {} ∧
                (∀a∈(ptr_span rp ∪ ptr_span out) - ptr_span cp. heap_typing t a = heap_typing ?s1 a)"
        by (rule nstep_avoid[OF st y1])
      have tY: "∀a∈ptr_span rp ∪ ptr_span out. heap_typing t a = heap_typing u a" using AV ty1Y ys by auto
      obtain A where A: "lframe A ?s1 t" "A ∩ ptr_span rp = {}"
        using nstep_out[OF st, of "ptr_span rp"] y1 ys by blast
      have h: "heap_MsLit_C t rp = v" using lframe_lit[OF A(1)] A(2) hv1 by (simp add: Int_commute)
      have a1: "root_ptr_valid (heap_typing t) rp" by (rule root_ptr_valid_cong[OF rpv(1)]) (use tY in simp)
      have a2: "root_ptr_valid (heap_typing t) out" by (rule root_ptr_valid_cong[OF ov(1)]) (use tY in simp)
      have a3: "ptr_span cp ∩ sr.ssfp t q = {}" using nstep_avoid[OF st c1] by blast
      show ?thesis
        using h tY a3 AV core.root_ptr_valid_ptr_valid[OF a1] core.root_ptr_valid_ptr_valid[OF a2] by simp
    qed
    have pk1: "pk q u ?s1" by (rule pk_frame[OF r fr1 dss])
    have sdv: "lit_of v sdiv 2 = int (lit_var (lit_of v))" using l0 by (simp add: sdiv2_nonneg lit_var_def)
    have sdb: "- 2147483648 ≤ lit_of v sdiv 2" "lit_of v sdiv 2 ≤ 2147483647"
      using sint_lt[of "x_C v"] sint_ge[of "x_C v"] by (auto simp: sdiv_int_def sgn_if)
    show ?thesis
      apply runs_to_vcg
      apply (all ‹(simp only: hv1')?›)
      apply (rule runs_to_weaken[OF SHI[unfolded One_nat_def]])
      subgoal premises PP for res t
      proof -
        have kt: "sskeep q inz t"
          and ty: "∀a∈ptr_span cp. heap_typing t a = heap_typing ?s1 a"
          using PP[folded One_nat_def] by simp_all
        from PP[folded One_nat_def, THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim disjE conjE exE)
          fix ss' R' assume rr: "res = Result 1" and st: "nstep q (ptr_span cp) ?s1 t" and vc: "IS_VALID(8 word) t cp" and pk2: "pk q ?s1 t"
            and h: "heap_w8 t cp ≠ 0" and rt: "sr.simp_rep t q ss'" and RR: "R ⊆ R'" and wt: "simp_wfB L B H F R' X Z ss'"
            and ot: "ok (sb ss')" and sk: "strk ss ss' x (lit_of v)"
          note Gt = G[OF st]
          note C = w8_cellS[OF al r k rpv ov st ty kt rt, of t]
          let ?r = "heap_w8.stack_ptr_release 1 cp t"
          obtain A where A: "lframe A t ?r" "A ∩ (ptr_span rp ∪ ptr_span out) = {}" "A ∩ sr.ssfp t q = {}"
            using C by blast
          have rel: "sskeep q inz ?r" "nstep q (ptr_span rp ∪ ptr_span out) u ?r"
            "∀a∈ptr_span rp ∪ ptr_span out. heap_typing ?r a = heap_typing u a" "sr.simp_rep ?r q ss'"
            using C rt by blast+
          have hl: "heap_MsLit_C ?r rp = v" using lframe_lit[OF A(1)] A(2) Gt by (auto simp: Int_commute)
          have pkr: "pk q u ?r" by (rule pk_trans[OF pk1 pk_trans[OF pk2 pk_frame[OF rt A(1) A(3)]]])
          have rvt: "root_ptr_valid (heap_typing t) cp" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
          have rbe: "(if sint (x_C v) sdiv 2 = best then 1 else 0) = rb" using sdv rb by simp
          show ?thesis
            unfolding rr apply simp
            apply runs_to_vcg
            using vc h Gt sdb rel hl pkr rvt rbe RR wt ot sk
            apply (auto simp: INT_MAX_def sint_sdiv2)
            done
        next
          fix ss' R' assume rr: "res = Result 1" and st: "nstep q (ptr_span cp) ?s1 t" and vc: "IS_VALID(8 word) t cp" and pk2: "pk q ?s1 t"
            and h: "heap_w8 t cp = 0" and rt: "sr.simp_rep t q ss'" and ns: "¬ satisfiable F"
            and wt: "simp_wf_full H F R' X Z (okF ss')" and uk: "ukeep ss ss'"
          note Gt = G[OF st]
          let ?t = "heap_w8_update (λh. h(out := 0)) t"
          let ?r = "heap_w8.stack_ptr_release 1 cp ?t"
          have lo: "lframe (ptr_span out) t ?t" by (rule lframe_heap_w8_upd0) simp
          have rt': "sr.simp_rep ?t q ss'" using sr.simp_rep_frame[OF rt lo] Gt by blast
          note C = w8_cellS[OF al r k rpv ov st ty kt rt, of ?t]
          obtain A where A: "lframe A ?t ?r" "A ∩ (ptr_span rp ∪ ptr_span out) = {}"
            using C by blast
          have rel: "sskeep q inz ?r" "nstep q (ptr_span rp ∪ ptr_span out) u ?r"
            "∀a∈ptr_span rp ∪ ptr_span out. heap_typing ?r a = heap_typing u a" "sr.simp_rep ?r q ss'"
            using C rt' by blast+
          have h0: "heap_w8 ?r out = 0" using lframe_w8[OF A(1), of out] A(2) by (auto simp: Int_commute)
          have rvt: "root_ptr_valid (heap_typing t) cp" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
          show ?thesis
            unfolding rr apply simp
            apply runs_to_vcg
            using vc h Gt rel h0 rvt ns wt uk
            apply auto
            done
        next
          assume rr: "res = Result 0" and dt: "dfr q ?s1 t" and ft: "fstepG q (ptr_span cp) ?s1 t"
            and tk: "∀a. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1) ⟶ heap_typing t a = heap_typing ?s1 a"
          let ?r = "heap_w8.stack_ptr_release 1 cp t"
          have tyS: "∀x∈ptr_span cp. heap_typing t x = d x" using ty ty1 by simp
          have lr: "lframe (ptr_span cp) t ?r" by (rule w8_stack_release_local[OF al tyS])
          have dr: "dfr q u ?r"
            by (rule dfr_cell[OF fr1 sfa(2) R1[THEN conjunct2] dt lr c1])
          have fr: "fstepG q (ptr_span rp ∪ ptr_span out) u ?r"
            by (rule fstepG_cell[OF fr1 sfa(2) R1[THEN conjunct2] fstepG_pre[OF nstep_refl y1 ft] _ lr]) (use dt in ‹simp add: dfr_def›)
          have kr: "sskeep q inz ?r" by (rule sk_rel_w8[OF al kt k])
          have tr: "∀a∈ptr_span rp ∪ ptr_span out. heap_typing ?r a = heap_typing u a"
          proof
            fix a assume a: "a ∈ ptr_span rp ∪ ptr_span out"
            then have "a ∉ ptr_span cp" using ys by blast
            then show "heap_typing ?r a = heap_typing u a" using lframe_typing_out[OF lr, of a] tk y1 ty1Y a by simp
          qed
          have rvt: "root_ptr_valid (heap_typing t) cp" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
          show ?thesis
            unfolding rr apply simp
            apply runs_to_vcg
            using dr fr kr tr rvt
            apply auto
            done
        qed
      qed
      done
  qed
  done

section ‹One attempt: ‹bs_try››

lemma bs_try_eq:
  "bs_try solver out bs clause candidate refs j best deleted_literals subsumed result⇩p = do {
    ret'_Bool'1 ← liftE (ms_clause_subsumes' clause candidate result⇩p);
    when (ret'_Bool'1 = 0) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
    p ← gets (λs. heap_MsLit_C s result⇩p);
    ret'_Bool'1 ← return (ms_lit_equal' p (MsLit_C 0xFFFFFFFE));
    condition (λs. ret'_Bool'1 ≠ 0)
      (do {
         when (subsumed = INT_MAX) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
         liftE (do { guard (λs. 0 ≤ 2147483649 + subsumed); guard (λs. subsumed < INT_MAX) });
         reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
         ret'_Bool'1 ← liftE (ms_simp_remove_clause' solver reference);
         when (ret'_Bool'1 = 0) (throw (Inl (Inl 0)));
         return (deleted_literals, 0, subsumed + 1)
       })
      (do {
         p ← gets (λs. heap_MsLit_C s result⇩p);
         ret'_Bool'1 ← return (ms_lit_equal' p (MsLit_C (- 1)));
         (deleted_literals, repeat) ←
           condition (λs. ret'_Bool'1 = 0)
             (do {
                when (deleted_literals = INT_MAX) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
                liftE (do { guard (λs. 0 ≤ 2147483649 + deleted_literals); guard (λs. deleted_literals < INT_MAX) });
                bs_str solver out refs j best deleted_literals result⇩p
              })
             (return (deleted_literals, 0));
         return (deleted_literals, repeat, subsumed)
       })
  }"
  unfolding bs_try_def bs_str_def by (rule refl)

lemma solver_fail'_skf:
  fixes inz :: lifted_globals
  assumes "sr.simp_rep s q ss" "sskeep q inz s" "⋀t. sskeep q inz t ⟹ sfailed q ss s t ⟹ Q (Result 0) t"
  shows "solver_fail' (bp q) ∙ s ⦃Q⦄"
  by (rule runs_to_weaken[OF runs_to_partial_runs_to_fuse[OF solver_fail'_sk[OF assms(2)] solver_fail'_sfailed[OF assms(1)]]])
     (use assms(3) in auto)

text ‹Cells ‹Y› (typed, non-stack, outside the footprint) across a simplifier step.›
lemma simp_step_cells:
  assumes st: "simp_step q s t" and y: "∀a∈Y. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  shows "∀a∈Y. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    "∀a∈Y. heap_typing t a = heap_typing s a"
proof -
  have A: "Y ∩ sr.ssfp t q = {} ∧ (∀a∈Y - {}. heap_typing t a = heap_typing s a)"
    by (rule nstep_avoid[OF nstep_simp[OF st] y])
  show "∀a∈Y. heap_typing t a = heap_typing s a" using A by simp
  then show "∀a∈Y. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using A y stack_free_pt[of _ "heap_typing t" "heap_typing s"] by auto
qed

lemma sfailed_cells:
  assumes f: "sfailed q ss s t" and y: "∀a∈Y. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  shows "Dead t (bp q)" "∀a∈Y. heap_typing t a = heap_typing s a" "simp_step q s t"
proof -
  have st: "simp_step q s t" and sd: "sr.SDead t q" using f by (simp_all add: sfailed_def)
  show "simp_step q s t" by (rule st)
  show "Dead t (bp q)" by (rule SDead_Dead[OF sd])
  show "∀a∈Y. heap_typing t a = heap_typing s a" by (rule simp_step_cells(2)[OF st y])
qed

lemma fstepG_sfailedX:
  assumes f: "sfailed q ss s t" and y: "∀a∈Y. a ∉ sr.ssfp s q ∧ fst (heap_typing s a) ∧ a ∉ stack_free (heap_typing s)"
  shows "fstepG q Y s t"
proof -
  have st: "simp_step q s t" and rt: "sr.simp_rep t q (sfail ss)" using f by (simp_all add: sfailed_def)
  show ?thesis by (rule fstepG_rep[OF rt nstep_simp[OF st] simp_step_cells(1)[OF st y]])
qed

lemma bs_try_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ca: "c ∈ arefs (ar (sb ss))" and cnl: "¬ c_learnt (cl (sb ss) c)" and cok: "cl_ok (clits (sb ss) c)"
    and cD: "slive ss c ∨ clits (sb ss) c ∈ set (units (root (α (sb ss))))"
    and xl: "slive ss x" and xs: "small L (sb ss) x" and xc: "x ≠ c"
    and rj: "heap_w32 u (refs +⇩p uint j) = x"
    and rpv: "root_ptr_valid (heap_typing u) rp" "ptr_span rp ∩ sr.ssfp u q = {}"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  shows "bs_try q out (bp q) (cpt u (sar (bp q)) (ar (sb ss)) c) (cpt u (sar (bp q)) (ar (sb ss)) x) refs j best del sub rp ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span rp ∪ ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃ss'. res = Result (del, 0, sub + 1) ∧ nstep q (ptr_span rp ∪ ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
             set (clits (sb ss) c) ⊆ set (clits (sb ss) x) ∧ rmk ss ss' x ∧
             simp_wfB L B H F (insert x R) X Z ss' ∧ slits ss' < slits ss ∧ sub + 1 ≤ INT_MAX) ∨
      (∃l ss' R'. res = Result (del + 1, if int (lit_var l) = best then 1 else 0, sub) ∧
             sstr (clits (sb ss) c) (clits (sb ss) x) l ∧
             nstep q (ptr_span rp ∪ ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧ R ⊆ R' ∧
             simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ strk ss ss' x l ∧ del + 1 ≤ INT_MAX) ∨
      (res = Result (del, 0, sub) ∧ nstep q (ptr_span rp ∪ ptr_span out) u t ∧ sr.simp_rep t q ss ∧ pk q u t ∧
             ¬ set (clits (sb ss) c) ⊆ set (clits (sb ss) x) ∧ (∄l. sstr (clits (sb ss) c) (clits (sb ss) x) l)) ∨
      (res = Exn (Inl (Inl 1)) ∧ nstep q (ptr_span rp ∪ ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
             (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl (Inl 0)) ∧ dfr q u t ∧ fstepG q (ptr_span rp ∪ ptr_span out) u t))⦄"
proof -
  note W = simp_wfBD[OF w]
  let ?C = "clits (sb ss) c" and ?D = "clits (sb ss) x" and ?Y = "ptr_span rp ∪ ptr_span out"
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  have xok: "cl_ok ?D" using swfB_live(5,6)[OF W(1) xR] by (auto simp: cl_ok_def valid_lit_def)
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(MsLit_C) ≠ typ_uinfo_t TYPE(stack_byte)"
    by simp_all
  have yu: "∀a∈?Y. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using root_cell_ok[OF rpv(1) nsb(2)] root_cell_ok[OF ov(1) nsb(1)] rpv(2) ov(2) by blast
  have Dc: "?C ∈ set (scur ss)"
  proof (cases "slive ss c")
    case True
    then have "c ∈ set (filter (slive ss) (cls (sb ss)))" by (simp add: slive_def)
    then show ?thesis by (simp add: scur_def)
  next
    case False then show ?thesis using cD by (simp add: scur_def)
  qed
  have subD: "∃D. (D ∈ set (map (clits (sb ss)) (filter (λu. slive ss u ∧ u ≠ x) (cls (sb ss)))) ∨
                   D ∈ set (units (root (α (sb ss))))) ∧ set D ⊆ set ?D" if "set ?C ⊆ set ?D"
    using cD xc that by (auto simp: slive_def)
  note SUB = bs_subsumes[OF r k w us ca cnl cok xl core.root_ptr_valid_ptr_valid[OF rpv(1)]]
  note SC = subsumes_spec_cases[OF cok xok]
  show ?thesis
    unfolding bs_try_eq
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF SUB])
    subgoal premises P for res t1
    proof -
      obtain vv where rr: "res = Result 1" and k1: "sskeep q inz t1" and t1: "t1 = heap_MsLit_C_update (λh. h(rp := vv)) u"
        and lv: "lit_of vv = subsumes_spec ?C ?D" using P by blast
      have fr: "lframe (ptr_span rp) u t1" unfolding t1 by (rule lframe_lit_upd)
      have R1: "sr.simp_rep t1 q ss ∧ sr.ssfp t1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr rpv(2)])
      have n1: "nstep q ?Y u t1" by (rule nstep_lframe[OF nstep_refl fr]) (use R1 in auto)
      have pk1: "pk q u t1" by (rule pk_frame[OF r fr rpv(2)])
      have ty1: "heap_typing t1 = heap_typing u" and hw: "heap_w32 t1 = heap_w32 u" and hl: "heap_MsLit_C t1 rp = vv"
        unfolding t1 by simp_all
      have y1: "∀a∈?Y. a ∉ sr.ssfp t1 q ∧ fst (heap_typing t1 a) ∧ a ∉ stack_free (heap_typing t1)"
        using yu R1 ty1 by simp
      have hj: "heap_w32 t1 (refs +⇩p uint j) = x" using hw rj by simp
      have vcases: "(lit_of vv = -2 ∧ set ?C ⊆ set ?D) ∨ (∃l. lit_of vv = l ∧ 0 ≤ l ∧ sstr ?C ?D l) ∨
                    (lit_of vv = -1 ∧ ¬ set ?C ⊆ set ?D ∧ (∄l. sstr ?C ?D l))"
      proof -
        consider "subsumes_spec ?C ?D = -1" | "subsumes_spec ?C ?D = -2" | "subsumes_spec ?C ?D ∈ set ?C"
          using SC(5) by blast
        then show ?thesis
        proof cases
          case 1 then show ?thesis using SC(4) lv by simp
        next
          case 2 then show ?thesis using SC(1) lv by simp
        next
          case 3
          then have "0 ≤ subsumes_spec ?C ?D" using cok by (auto simp: cl_ok_def)
          then obtain l where "sstr ?C ?D l" using SC(2) by blast
          then show ?thesis using SC(3) lv ‹0 ≤ subsumes_spec ?C ?D› by auto
        qed
      qed
      have FAIL: "solver_fail' (bp q) ∙ t1 ⦃λr t. r = Result 0 ∧ sskeep q inz t ∧ dfr q u t ∧ fstepG q ?Y u t ∧
                      (∀a∈?Y. heap_typing t a = heap_typing u a)⦄"
        apply (rule solver_fail'_skf[OF R1[THEN conjunct1] k1])
        subgoal premises P for t
          using sfailed_cells(2)[OF P(2) y1] dfr_nstep[OF n1 _ dfr_sfailed[OF P(2)]] ty1 P(1)
            fstepG_preS[OF n1 y1 fstepG_sfailedX[OF P(2) y1] subset_refl] by simp
        done
      from vcases show ?thesis
      proof (elim disjE conjE exE)
        assume v2: "lit_of vv = -2" and sb: "set ?C ⊆ set ?D"
        note RM = ms_simp_remove_clause'_pk[OF RH RF RS R1[THEN conjunct1] k1 ed w us xl subD[OF sb]]
        show ?thesis
          unfolding rr apply simp
          supply FAIL[runs_to_vcg] hl[simp] hj[simp] v2[simp] ms_lit_equal'_spec[simp]
          apply runs_to_vcg
          apply (all ‹(rule runs_to_weaken[OF RM])?›)
          apply (all ‹(use cnt in ‹auto simp: INT_MAX_def›; fail)?›)
          subgoal premises PR for res2 t2
          proof -
            have k2: "sskeep q inz t2" using PR by blast
            have ty2: "∀a∈?Y. heap_typing t2 a = heap_typing u a" using PR y1 ty1 by auto
            from PR(2)[THEN conjunct2, THEN conjunct2] show ?thesis
            proof (elim conjE disjE exE)
              fix ss' assume r2: "res2 = Result 1" and st2: "simp_step q t1 t2" and pk2: "pk q t1 t2"
                and rm: "rmk ss ss' x" and rt2: "sr.simp_rep t2 q ss'" and w2: "simp_wfB L B H F (insert x R) X Z ss'"
                and sl2: "slits ss' < slits ss"
              have n2: "nstep q ?Y u t2" by (rule nstep_trans[OF n1 nstep_simp[OF st2] y1])
              have sbd: "sub + 1 ≤ INT_MAX" using PR cnt by (auto simp: INT_MAX_def)
              show ?thesis
                unfolding r2 apply simp
                apply runs_to_vcg
                using k2 ty2 n2 rt2 pk_trans[OF pk1 pk2] sb rm w2 sl2 sbd by auto
            next
              assume r2: "res2 = Result 0" and d2: "Dead t2 (bp q)" and f2: "fstepG q {} t1 t2"
              have "dfr q t1 t2" using PR d2 by (auto simp: dfr_def)
              have d2': "dfr q u t2" by (rule dfr_nstep[OF n1 _ ‹dfr q t1 t2›]) (simp add: ty1)
              have f2': "fstepG q ?Y u t2" by (rule fstepG_preS[OF n1 y1 f2]) simp
              show ?thesis
                unfolding r2 apply simp
                apply runs_to_vcg
                using k2 ty2 d2' f2' by auto
            qed
          qed
          done
      next
        fix l assume vl: "lit_of vv = l" and l0: "0 ≤ l" and sl: "sstr ?C ?D l"
        have rp1: "root_ptr_valid (heap_typing t1) rp" "ptr_span rp ∩ sr.ssfp t1 q = {}"
          "root_ptr_valid (heap_typing t1) out" "ptr_span out ∩ sr.ssfp t1 q = {}"
          using rpv ov ty1 R1 by simp_all
        have he: "ms_lit_equal' vv (MsLit_C 0xFFFFFFFE) = 0" "ms_lit_equal' vv (MsLit_C (- 1)) = 0"
          using vl l0 by (simp_all add: ms_lit_equal'_spec)
        note BS = bs_str_spec[OF R1[THEN conjunct1] k1 ed w us Ld ln okc bt SH xl xs Dc sl[folded vl] l0[folded vl] refl hj hl
                    rp1, of best del]
        show ?thesis
          unfolding rr apply simp
          supply FAIL[runs_to_vcg] hl[simp] hj[simp] he[simp]
          apply runs_to_vcg
          apply (all ‹(rule runs_to_weaken[OF BS])?›)
          subgoal using cnt by (simp add: INT_MAX_def)
          subgoal using cnt by (simp add: INT_MAX_def)
          subgoal premises PB for res3 t3
          proof -
            have k3: "sskeep q inz t3" and ty3: "∀a∈?Y. heap_typing t3 a = heap_typing u a" using PB ty1 by auto
            from PB(2)[THEN conjunct2, THEN conjunct2] show ?thesis
            proof (elim disjE conjE exE)
              fix ss' R' assume r3: "res3 = Result (del + 1, if int (lit_var (lit_of vv)) = best then 1 else 0)"
                and n3: "nstep q ?Y t1 t3" and hl3: "heap_MsLit_C t3 rp = vv" and rt3: "sr.simp_rep t3 q ss'"
                and pk3: "pk q t1 t3" and RR: "R ⊆ R'" and w3: "simp_wfB L B H F R' X Z ss'" and o3: "ok (sb ss')"
                and sk3: "strk ss ss' x (lit_of vv)"
              have n13: "nstep q ?Y u t3" by (rule nstep_trans[OF n1 n3 y1])
              have dbd: "del + 1 ≤ INT_MAX" using PB cnt by (auto simp: INT_MAX_def)
              show ?thesis
                unfolding r3 apply simp
                using k3 ty3 n13 rt3 pk_trans[OF pk1 pk3] RR w3 o3 sk3 sl vl dbd by auto
            next
              fix ss' R' assume r3: "res3 = Exn (Inl (Inl 1))" and n3: "nstep q ?Y t1 t3" and h0: "heap_w8 t3 out = 0"
                and ns: "¬ satisfiable F" and rt3: "sr.simp_rep t3 q ss'" and wf3: "simp_wf_full H F R' X Z (okF ss')"
                and uk3: "ukeep ss ss'"
              have n13: "nstep q ?Y u t3" by (rule nstep_trans[OF n1 n3 y1])
              show ?thesis
                unfolding r3 apply simp
                using k3 ty3 n13 h0 ns rt3 wf3 uk3 by auto
            next
              assume r3: "res3 = Exn (Inl (Inl 0))" and d3: "dfr q t1 t3" and f3: "fstepG q ?Y t1 t3"
              have d3': "dfr q u t3" by (rule dfr_nstep[OF n1 _ d3]) (simp add: ty1)
              have f3': "fstepG q ?Y u t3" by (rule fstepG_preS[OF n1 y1 f3 subset_refl])
              show ?thesis
                unfolding r3 apply simp
                using k3 ty3 d3' f3' by auto
            qed
          qed
          done
      next
        assume v1: "lit_of vv = -1" and ns: "¬ set ?C ⊆ set ?D" and nl: "∄l. sstr ?C ?D l"
        show ?thesis
          unfolding rr apply simp
          supply hl[simp] v1[simp] ms_lit_equal'_spec[simp]
          apply runs_to_vcg
          using k1 ty1 n1 R1 pk1 ns nl by auto
      qed
    qed
    done
qed

section ‹Bookkeeping of a removal (‹rmk›)›

lemma rmk_props:
  assumes rm: "rmk ss ss' x" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
  shows "length (s_occ ss') = length (s_occ ss)" "⋀v. v < length (s_occ ss) ⟹ fst (s_occ ss' ! v) = fst (s_occ ss ! v)"
    "s_queue ss' = s_queue ss" "s_bwd_assigns ss' = s_bwd_assigns ss" "s_tmpunit ss' = s_tmpunit ss"
    "s_subsumption_lim ss' = s_subsumption_lim ss" "s_use_simp ss' = s_use_simp ss"
    "nv (sb ss') = nv (sb ss)" "lrn (sb ss') = lrn (sb ss)" "trail (sb ss') = trail (sb ss)" "ok (sb ss') = ok (sb ss)"
    "cls (sb ss') = cls (sb ss)" "arefs (ar (sb ss')) = arefs (ar (sb ss))"
    "⋀w. slive ss' w ⟷ slive ss w ∧ w ≠ x"
    "⋀w. alive (ar (sb ss')) w ⟷ alive (ar (sb ss)) w ∧ w ≠ x"
    "⋀w. w ∈ arefs (ar (sb ss)) ⟹ w ≠ x ⟹ cl (sb ss') w = cl (sb ss) w"
    "⋀w. w ∈ arefs (ar (sb ss)) ⟹ w ≠ x ⟹ clits (sb ss') w = clits (sb ss) w"
proof -
  note W = simp_wfBD[OF w]
  obtain ss1 where r1: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1" and e: "ss' = ss1⦇sb := remove_eff (sb ss) x⦈"
    using rm by (auto simp: rmk_def)
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note F = simp_wf_fullD[OF W(2)]
  have lo: "length (s_occ ss) = nv (sb ss)" using F(6,7,12) us by (simp add: qh0_def)
  have ok1: "rml_ok (clits (sb ss) x) (nv (sb ss)) ss ss1"
    by (rule rml_ok[OF r1]) (use swfB_live(5)[OF W(1) xR] lo in ‹auto simp: valid_lit_def›)
  then obtain N OC D HS IX where s1: "ss1 = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    and lOC: "length OC = length (s_occ ss)" and fOC: "∀v<length OC. fst (OC ! v) = fst (s_occ ss ! v)"
    unfolding rml_ok_def by (elim exE conjE) (rule that, assumption, assumption, blast)
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  have xa: "x ∈ arefs (ar (sb ss))" by (rule swfB_live(3)[OF W(1) xR])
  note RA = remove_alive_w2[OF aw xa]
  show "length (s_occ ss') = length (s_occ ss)" using lOC by (simp add: e s1)
  show "v < length (s_occ ss) ⟹ fst (s_occ ss' ! v) = fst (s_occ ss ! v)" for v using fOC lOC by (simp add: e s1)
  show "s_queue ss' = s_queue ss" "s_bwd_assigns ss' = s_bwd_assigns ss" "s_tmpunit ss' = s_tmpunit ss"
    "s_subsumption_lim ss' = s_subsumption_lim ss" "s_use_simp ss' = s_use_simp ss"
    by (simp_all add: e s1)
  show "nv (sb ss') = nv (sb ss)" "lrn (sb ss') = lrn (sb ss)" "trail (sb ss') = trail (sb ss)" "ok (sb ss') = ok (sb ss)"
    "cls (sb ss') = cls (sb ss)"
    by (simp_all add: e s1 remove_eff_def detach_eff_def Let_def mark_dirty_def)
  show "arefs (ar (sb ss')) = arefs (ar (sb ss))" using RA(1) by (simp add: e s1)
  show "slive ss' w ⟷ slive ss w ∧ w ≠ x" for w
    using slive_remove[OF aw xa, of ss'] by (simp add: e s1 slive_def)
  show "alive (ar (sb ss')) w ⟷ alive (ar (sb ss)) w ∧ w ≠ x" for w using RA(2) by (simp add: e s1)
  show "w ∈ arefs (ar (sb ss)) ⟹ w ≠ x ⟹ cl (sb ss') w = cl (sb ss) w" for w using RA(3) by (simp add: e s1)
  show "w ∈ arefs (ar (sb ss)) ⟹ w ≠ x ⟹ clits (sb ss') w = clits (sb ss) w" for w
    using RA(3) by (simp add: e s1 clits_def)
qed

text ‹Occurrence entries with mark 0 are live clauses.›
lemma occ_mark0_slive:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and v: "v < length (s_occ ss)"
    and r: "r ∈ set (fst (s_occ ss ! v))" and m: "c_mark (cl (sb ss) r) = 0"
  shows "slive ss r"
proof -
  note W = simp_wfBD[OF w]
  have F1: "simp_wf_occ H F R X Z (qh0 ss)" by (rule simp_wf_fullD(1)[OF W(2)])
  have oi: "occ_inv ss" using simp_wf_occD(4)[OF F1] us
    by (simp add: qh0_def occ_inv_def clits_def cl_def)
  have oe: "occ_ext X ss" using simp_wf_occD(3)[OF F1] us
    by (simp add: qh0_def occ_ext_def)
  have ra: "r ∈ arefs (ar (sb ss))" using oi v r by (auto simp: occ_inv_def occ_ok_def)
  have rX: "r ∉ X" "r ∉ set (lrn (sb ss))" using oe v r by (auto simp: occ_ext_def occ_refs_ok_def)
  note S5 = swfBD(6)[OF W(1)]
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF S5])
  have al: "alive (ar (sb ss)) r" by (rule SW5_mark_alive[OF S5 ra]) (use m in ‹simp add: cl_def›)
  have sl: "a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r ∈ set (a_slots (ar (sb ss)))"
    "s_ref (a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r) = r"
    using aidx_props_w2[OF aw ra] by simp_all
  have rZ: "r ∉ Z"
  proof
    assume "r ∈ Z"
    then have "c_mark (s_cl (a_slots (ar (sb ss)) ! aidx (ar (sb ss)) r)) = 1"
      using S5 sl unfolding SW5_def by metis
    then show False using m by (simp add: cl_def aclause_def)
  qed
  have "r ∈ db_refs (SD R (sb ss)) ∪ X ∪ Z" using S5 al unfolding SW5_def by blast
  then have "r ∈ set (cls (sb ss))" "r ∉ R" using rX rZ by (auto simp: db_refs_drop)
  then show ?thesis using slive_swfB[OF W(1)] by blast
qed

section ‹One attempt inside its ‹result› cell (‹bs_tryc›)›

definition bs_tryc :: "MsSimpSolver_C ptr ⇒ 8 word ptr ⇒ MsSolver_C ptr ⇒ MsClause_C ptr ⇒ MsClause_C ptr ⇒ 32 word ptr ⇒
    64 word ⇒ int ⇒ int ⇒ int ⇒ ((8 word + 'a) + 'b, int × 8 word × int, lifted_globals) exn_monad" where
  "bs_tryc solver out bs clause candidate refs j best deleted_literals subsumed ≡
     heap_MsLit_C.guard_with_fresh_stack_ptr 1 (λt. UNIV)
       (bs_try solver out bs clause candidate refs j best deleted_literals subsumed)"

lemma bs_jbody_eq:
  "bs_jbody solver out bs clause reference⇩p list refs best cnt = (λ(deleted_literals, j, subsumed). do {
     guard (λs. IS_VALID(MsClause_C) s clause);
     condition (λs. mark_C (heap_MsClause_C s clause) ≠ 0)
       (throw (Inr (cnt, deleted_literals, subsumed)))
       skip;
     guard (λs. IS_VALID(32 word) s (refs +⇩p uint j));
     reference ← gets (λs. heap_w32 s (refs +⇩p uint j));
     candidate ← gets_the (ms_arena_get' (sar bs) reference);
     when (candidate = NULL) (do { ret ← liftE (solver_fail' bs); throw (Inl (Inl ret)) });
     guard (λs. IS_VALID(MsClause_C) s candidate);
     ret ← gets (λs. mark_C (heap_MsClause_C s candidate) = 0);
     ret ← liftE (do { guard (λs. ret ⟶ IS_VALID(32 word) s reference⇩p);
                       gets (λs. if ret ∧ heap_w32 s (refs +⇩p uint j) ≠ heap_w32 s reference⇩p then (1::int) else 0) });
     ret ← liftE (condition (λs. ret ≠ 0)
                    (do { guard (λs. IS_VALID(MsSimpSolver_C) s solver);
                          ret ← gets (λs. subsumption_lim_C (heap_MsSimpSolver_C s solver) = - 1);
                          condition (λs. ret) (return 1)
                            (gets (λs. if sint (UCAST(64 → 32 signed) (lsize s candidate)) < sint (subsumption_lim_C (heap_MsSimpSolver_C s solver))
                                       then 1 else 0)) })
                    (return (0::int)));
     (deleted_literals, repeat, subsumed) ←
       condition (λs. ret ≠ 0)
         (bs_tryc solver out bs clause candidate refs j best deleted_literals subsumed)
         (return (deleted_literals, 0, subsumed));
     liftE (do { j ← return (if repeat = 0 then j + 1 else j);
                 (deleted_literals, j, subsumed) ← return (deleted_literals, j, subsumed);
                 guard (λs. IS_VALID(MsCRefVec_C) s list);
                 return (deleted_literals, j, subsumed) })
   })"
  unfolding bs_jbody_def bs_tryc_def by (rule refl)

lemma bs_tryc_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ca: "c ∈ arefs (ar (sb ss))" and cnl: "¬ c_learnt (cl (sb ss) c)" and cok: "cl_ok (clits (sb ss) c)"
    and cD: "slive ss c ∨ clits (sb ss) c ∈ set (units (root (α (sb ss))))"
    and xl: "slive ss x" and xs: "small L (sb ss) x" and xc: "x ≠ c"
    and rj: "heap_w32 u (refs +⇩p uint j) = x"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  shows "bs_tryc q out (bp q) (cpt u (sar (bp q)) (ar (sb ss)) c) (cpt u (sar (bp q)) (ar (sb ss)) x) refs j best del sub ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃ss'. res = Result (del, 0, sub + 1) ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
             set (clits (sb ss) c) ⊆ set (clits (sb ss) x) ∧ rmk ss ss' x ∧
             simp_wfB L B H F (insert x R) X Z ss' ∧ slits ss' < slits ss ∧ sub + 1 ≤ INT_MAX) ∨
      (∃l ss' R'. res = Result (del + 1, if int (lit_var l) = best then 1 else 0, sub) ∧
             sstr (clits (sb ss) c) (clits (sb ss) x) l ∧
             nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧ R ⊆ R' ∧
             simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ strk ss ss' x l ∧ del + 1 ≤ INT_MAX) ∨
      (res = Result (del, 0, sub) ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss ∧ pk q u t ∧
             ¬ set (clits (sb ss) c) ⊆ set (clits (sb ss) x) ∧ (∄l. sstr (clits (sb ss) c) (clits (sb ss) x) l)) ∨
      (res = Exn (Inl (Inl 1)) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
             (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl (Inl 0)) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))⦄"
  unfolding bs_tryc_def
  apply (rule MsLit_C.runs_to_guard_with_fresh_stack_ptr)
  subgoal premises PA for d p vs
  proof -
    have al: "(p, d) ∈ stack_allocs 1 𝒮 TYPE(MsLit_C) (heap_typing u)" using PA by simp
    let ?s1 = "heap_MsLit_C.stack_ptr_acquire 1 vs p d u"
    note sfa = stack_alloc_facts[OF al]
    note AQ = lit_stack_acquireS[OF al, of vs]
    have fr1: "lframe (ptr_span p) u ?s1" and ty1: "heap_typing ?s1 = d" using AQ by simp_all
    have dss: "ptr_span p ∩ sr.ssfp u q = {}" using sr.simp_rep_stack_disj[OF r] sfa(2) by blast
    have R1: "sr.simp_rep ?s1 q ss ∧ sr.ssfp ?s1 q = sr.ssfp u q" by (rule sr.simp_rep_frame[OF r fr1 dss])
    have k1: "sskeep q inz ?s1" by (rule sk_acq_MsLit_C[OF k al])
    have rv1: "root_ptr_valid (heap_typing ?s1) p" using sfa(3) ty1 by simp
    have nsb: "typ_uinfo_t TYPE(MsLit_C) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)"
      by simp_all
    have ou: "∀a∈ptr_span out. fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
      by (rule root_cell_ok[OF ov(1) nsb(2)])
    have op: "ptr_span out ∩ ptr_span p = {}" using ou sfa(2) by blast
    have tyo1: "∀a∈ptr_span out. heap_typing ?s1 a = heap_typing u a" using lframe_typing_out[OF fr1] op by blast
    have ov1: "root_ptr_valid (heap_typing ?s1) out" "ptr_span out ∩ sr.ssfp ?s1 q = {}"
      using root_ptr_valid_cong[OF ov(1), of "heap_typing ?s1"] tyo1 ov(2) R1 by auto
    have pd: "ptr_span p ∩ sr.ssfp ?s1 q = {}" using dss R1 by simp
    have hj: "heap_w32 ?s1 (refs +⇩p uint j) = x" using rj by (simp add: heap_MsLit_C.stack_ptr_acquire_def)
    have ce: "cpt ?s1 (sar (bp q)) A r = cpt u (sar (bp q)) A r" for A r
      by (rule cpt_heap_eq) (simp add: heap_MsLit_C.stack_ptr_acquire_def)
    have c1: "∀a∈ptr_span p. a ∉ sr.ssfp ?s1 q ∧ fst (heap_typing ?s1 a) ∧ a ∉ stack_free (heap_typing ?s1)"
      using root_cell_ok[OF rv1 nsb(1)] pd by blast
    note BT = bs_try_spec[OF R1[THEN conjunct1] k1 ed w us Ld ln okc bt SH RH RF RS ca cnl cok cD xl xs xc hj rv1 pd ov1 cnt,
                 of best, unfolded ce]
    have pk1: "pk q u ?s1" by (rule pk_frame[OF r fr1 dss])
    show ?thesis
      apply (rule runs_to_weaken[OF BT])
      subgoal premises P for res t
      proof -
        have kt: "sskeep q inz t" and ty: "∀a∈ptr_span p ∪ ptr_span out. heap_typing t a = heap_typing ?s1 a"
          using P by simp_all
        let ?r = "heap_MsLit_C.stack_ptr_release 1 p t"
        have tyS: "∀a∈ptr_span p. heap_typing t a = d a" using ty ty1 by simp
        have lr: "lframe (ptr_span p) t ?r" by (rule lit_stack_release_localS[OF al tyS])
        have kr: "sskeep q inz ?r" by (rule sk_rel_MsLit_C[OF al kt k])
        have tyo: "∀a∈ptr_span out. heap_typing ?r a = heap_typing u a"
        proof
          fix a assume a: "a ∈ ptr_span out"
          then have "a ∉ ptr_span p" using op by blast
          then show "heap_typing ?r a = heap_typing u a" using lframe_typing_out[OF lr, of a] ty tyo1 a by simp
        qed
        have rvt: "root_ptr_valid (heap_typing t) p" by (rule root_ptr_valid_cong[OF rv1]) (use ty in simp)
        have w8r: "heap_w8 ?r out = heap_w8 t out" using lframe_w8[OF lr] op by (simp add: Int_commute)
        have G: "nstep q (ptr_span out) u ?r ∧ sr.simp_rep ?r q ss' ∧ (pk q ?s1 t ⟶ pk q u ?r)"
          if st: "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" and rt: "sr.simp_rep t q ss'" for ss'
        proof -
          have W: "nstep q (ptr_span out) u ?r ∧ sr.simp_rep ?r q ss' ∧ sr.ssfp ?r q = sr.ssfp t q"
            by (rule cell_wrapN[OF r sfa(2) fr1 rv1 nsb(1) st rt lr])
          have dS: "ptr_span p ∩ sr.ssfp t q = {}" using nstep_avoid[OF st c1] by blast
          have "pk q t ?r" by (rule pk_frame[OF rt lr dS])
          then show ?thesis using W pk_trans[OF pk1 pk_trans] by blast
        qed
        have D: "dfr q u ?r" if d: "dfr q ?s1 t"
          by (rule dfr_cell[OF fr1 sfa(2) R1[THEN conjunct2] d lr c1])
        have DF: "fstepG q (ptr_span out) u ?r" if d: "dfr q ?s1 t" and f: "fstepG q (ptr_span p ∪ ptr_span out) ?s1 t"
          by (rule fstepG_cell[OF fr1 sfa(2) R1[THEN conjunct2] _ _ lr]) (use f d in ‹simp_all add: Un_commute dfr_def›)
        from P[THEN conjunct2, THEN conjunct2] show ?thesis
        proof (elim disjE exE conjE)
          fix ss' assume "res = Result (del, 0, sub + 1)" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "sr.simp_rep t q ss'"
            "pk q ?s1 t" "set (clits (sb ss) c) ⊆ set (clits (sb ss) x)" "rmk ss ss' x"
            "simp_wfB L B H F (insert x R) X Z ss'" "slits ss' < slits ss" "sub + 1 ≤ INT_MAX"
          then show ?thesis using G[of ss'] kr tyo rvt by auto
        next
          fix l ss' R' assume "res = Result (del + 1, if int (lit_var l) = best then 1 else 0, sub)"
            "sstr (clits (sb ss) c) (clits (sb ss) x) l" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "sr.simp_rep t q ss'"
            "pk q ?s1 t" "R ⊆ R'" "simp_wfB L B H F R' X Z ss'" "ok (sb ss')" "strk ss ss' x l" "del + 1 ≤ INT_MAX"
          then show ?thesis using G[of ss'] kr tyo rvt by auto
        next
          assume "res = Result (del, 0, sub)" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "sr.simp_rep t q ss"
            "pk q ?s1 t" "¬ set (clits (sb ss) c) ⊆ set (clits (sb ss) x)" "∄l. sstr (clits (sb ss) c) (clits (sb ss) x) l"
          then show ?thesis using G[of ss] kr tyo rvt by auto
        next
          fix ss' R' assume "res = Exn (Inl (Inl 1))" "nstep q (ptr_span p ∪ ptr_span out) ?s1 t" "heap_w8 t out = 0"
            "¬ satisfiable F" "sr.simp_rep t q ss'" "simp_wf_full H F R' X Z (okF ss')" "ukeep ss ss'"
          then show ?thesis using G[of ss'] kr tyo w8r rvt by auto
        next
          assume "res = Exn (Inl (Inl 0))" "dfr q ?s1 t" "fstepG q (ptr_span p ∪ ptr_span out) ?s1 t"
          then show ?thesis using D DF kr tyo rvt by auto
        qed
      qed
      done
  qed
  done

section ‹The body of the occurrence-list loop (‹bs_jbody›)›

lemma simp_wfB_occ:
  assumes w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
  shows "occ_inv ss" "occ_ext X ss"
proof -
  note W = simp_wfBD[OF w]
  have F1: "simp_wf_occ H F R X Z (qh0 ss)" by (rule simp_wf_fullD(1)[OF W(2)])
  show "occ_inv ss" using simp_wf_occD(4)[OF F1] us by (simp add: qh0_def occ_inv_def clits_def cl_def)
  show "occ_ext X ss" using simp_wf_occD(3)[OF F1] us by (simp add: qh0_def occ_ext_def)
qed

lemma slive_len:
  assumes w: "simp_wfB L B H F R X Z ss" and xl: "slive ss x"
  shows "length (clits (sb ss) x) < 2^31"
proof -
  note W = simp_wfBD[OF w]
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note V = swfB_live(5,6)[OF W(1) xR]
  have s: "set (map lit_var (clits (sb ss) x)) ⊆ {..<nv (sb ss)}" using V(1) by (auto simp: valid_lit_def)
  have "length (clits (sb ss) x) = card (set (map lit_var (clits (sb ss) x)))"
    using distinct_card[OF V(2)] by simp
  also have "… ≤ nv (sb ss)" using card_mono[OF _ s] by simp
  finally show ?thesis using W(7) by simp
qed

lemma bs_jbody_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr" and refp :: "32 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ca: "c ∈ arefs (ar (sb ss))" and cnl: "¬ c_learnt (cl (sb ss) c)" and cok: "cl_ok (clits (sb ss) c)"
    and cD: "slive ss c ∨ clits (sb ss) c ∈ set (units (root (α (sb ss))))"
    and cp: "cpt u (sar (bp q)) (ar (sb ss)) c = cp"
    and bl: "b < length (s_occ ss)" and lp: "oref u (socc q) b = lp"
    and rf: "MsCRefVec_C.data_C (heap_MsCRefVec_C u lp) = refs"
    and jl: "unat j < length (fst (s_occ ss ! b))"
    and rpv: "root_ptr_valid (heap_typing u) refp" "heap_w32 u refp = c"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
  defines "x ≡ fst (s_occ ss ! b) ! unat j"
  shows "bs_jbody q out (bp q) cp refp lp refs (int b) cn (del, j, sub) ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((res = Exn (Inr (cn, del, sub)) ∧ t = u ∧ c_mark (cl (sb ss) c) ≠ 0) ∨
      (res = Result (del, j + 1, sub) ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss ∧ pk q u t ∧
             (slive ss x ∧ small L (sb ss) x ∧ x ≠ c ⟶
              ¬ set (clits (sb ss) c) ⊆ set (clits (sb ss) x) ∧ (∄l. sstr (clits (sb ss) c) (clits (sb ss) x) l))) ∨
      (∃ss'. res = Result (del, j + 1, sub + 1) ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
             slive ss x ∧ x ≠ c ∧ rmk ss ss' x ∧ simp_wfB L B H F (insert x R) X Z ss' ∧ slits ss' < slits ss ∧
             sub + 1 ≤ INT_MAX) ∨
      (∃l ss' R'. res = Result (del + 1, if int (lit_var l) = int b then j else j + 1, sub) ∧
             slive ss x ∧ small L (sb ss) x ∧ x ≠ c ∧ sstr (clits (sb ss) c) (clits (sb ss) x) l ∧
             nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧ R ⊆ R' ∧
             simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ strk ss ss' x l ∧ del + 1 ≤ INT_MAX) ∨
      (res = Exn (Inl (Inl 1)) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
             (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl (Inl 0)) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))⦄"
proof -
  note W = simp_wfBD[OF w]
  let ?xs = "fst (s_occ ss ! b)"
  have AR: "arena_rep u (sar (bp q)) (ar (sb ss))" by (rule solver_rep_arena[OF sr.simp_rep_base[OF r]])
  have aw: "arena_wf' (ar (sb ss))" by (rule SW5_arena[OF swfBD(6)[OF W(1)]])
  note OR = sr_simp_rep_occ[OF r]
  have cr: "cref.rep u lp ?xs" using occ_rep_entry[OF OR bl] lp by simp
  have hx: "heap_w32 u (refs +⇩p uint j) = x"
    using occ_rep_refs_val[OF OR bl jl] lp rf unfolding x_def uint_nat by simp
  have vx: "IS_VALID(32 word) u (refs +⇩p uint j)"
    using cref.rep_cell_valid[OF cr, of "unat j"] cref.rep_cap[OF cr] jl rf unfolding uint_nat by simp
  note OI = simp_wfB_occ[OF w us]
  have xin: "x ∈ set ?xs" using jl by (simp add: x_def)
  have xa: "x ∈ arefs (ar (sb ss))" using OI(1) bl xin by (auto simp: occ_inv_def occ_ok_def)
  have get: "ms_arena_get' (sar (bp q)) x u = Some (cpt u (sar (bp q)) (ar (sb ss)) x)"
    using ms_arena_get'_spec_w2[OF AR aw] xa by simp
  have xcr: "clause_rep u (cpt u (sar (bp q)) (ar (sb ss)) x) (cl (sb ss) x)"
    using arena_rep_cpt_w2(1)[OF AR aw xa] by (simp add: cl_def)
  have ccr: "clause_rep u cp (cl (sb ss) c)"
    using arena_rep_cpt_w2(1)[OF AR aw ca] cp by (simp add: cl_def)
  have mk: "mark_C (heap_MsClause_C u cp) = c_mark (cl (sb ss) c)"
    "mark_C (heap_MsClause_C u (cpt u (sar (bp q)) (ar (sb ss)) x)) = c_mark (cl (sb ss) x)"
    using ccr xcr by (simp_all add: clause_rep_def clause_fields_def)
  have vc: "IS_VALID(MsClause_C) u cp" "IS_VALID(MsClause_C) u (cpt u (sar (bp q)) (ar (sb ss)) x)"
    using clause_rep_valid[OF ccr] clause_rep_valid[OF xcr] by simp_all
  have vr: "IS_VALID(32 word) u refp" by (rule core.root_ptr_valid_ptr_valid[OF rpv(1)])
  have sl0: "c_mark (cl (sb ss) x) = 0 ⟹ slive ss x" by (rule occ_mark0_slive[OF w us bl xin])
  have sc: "sint (subsumption_lim_C (heap_MsSimpSolver_C u q)) = L"
    using sr.simp_rep_scalars_heap[OF r] Ld by (simp add: simp_scalars_def)
  have lm: "(subsumption_lim_C (heap_MsSimpSolver_C u q) = - 1) = (L = - 1)"
    using sc by (metis sint_n1 word_sint.Rep_inject)
  have ls: "sint (UCAST(64 → 32 signed) (lsize u (cpt u (sar (bp q)) (ar (sb ss)) x))) = int (length (clits (sb ss) x))"
    if "c_mark (cl (sb ss) x) = 0"
  proof -
    have "length (clits (sb ss) x) < 2^31" by (rule slive_len[OF w sl0[OF that]])
    then show ?thesis using clause_cells(1)[OF xcr] sint_ucast_64_s32[of "lsize u (cpt u (sar (bp q)) (ar (sb ss)) x)"]
      by (simp add: clits_def)
  qed
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
  have yo: "∀a∈ptr_span out. a ∉ sr.ssfp u q ∧ fst (heap_typing u a) ∧ a ∉ stack_free (heap_typing u)"
    using root_cell_ok[OF ov(1) nsb] ov(2) by blast
  have FAIL: "solver_fail' (bp q) ∙ u ⦃λr t. r = Result 0 ∧ sskeep q inz t ∧ dfr q u t ∧ fstepG q (ptr_span out) u t ∧
                  (∀a∈ptr_span out. heap_typing t a = heap_typing u a)⦄"
    apply (rule solver_fail'_skf[OF r k])
    subgoal premises P for t using sfailed_cells(2)[OF P(2) yo] dfr_sfailed[OF P(2)] fstepG_sfailedX[OF P(2) yo] P(1) by simp
    done
  have LV: "IS_VALID(MsCRefVec_C) t lp" if rt: "sr.simp_rep t q ss'" and pt: "pk q u t" for t ss'
  proof -
    note OR' = sr_simp_rep_occ[OF rt]
    have e: "odata t (socc q) = odata u (socc q)" "osize t (socc q) = osize u (socc q)" using pt by (simp_all add: pk_def)
    have "b < ocap t (socc q)" using occ_rep_len[OF OR] occ_rep_len[OF OR'] occ_rep_cap[OF OR'] e bl by simp
    then show ?thesis using oref_valid[OF OR', of b] e lp by simp
  qed
  have sm0: "slive ss x ⟹ c_mark (cl (sb ss) x) = 0" by (simp add: slive_def)
  have sbq: "sar (bp q) = PTR(MsArena_C) &(q→[''base_C'', ''arena_C''])" by simp
  have vq: "IS_VALID(MsSimpSolver_C) u q" by (rule sr.simp_rep_valid[OF r])
  have vlp: "IS_VALID(MsCRefVec_C) u lp" by (rule LV[OF r pk_refl])
  show ?thesis
    unfolding bs_jbody_eq prod.case
    supply hx[simp] vx[simp] get[unfolded sbq, simp] mk[unfolded sbq, simp] vc[unfolded sbq, simp] vr[simp] rpv(2)[simp] k[simp]
      vq[simp] vlp[simp] r[simp] FAIL[runs_to_vcg] lm[simp] ls[unfolded sbq, simp] sc[simp]
    apply runs_to_vcg
    apply (all ‹(rule runs_to_weaken[OF bs_tryc_spec[OF r k ed w us Ld ln okc bt SH RH RF RS ca cnl cok cD _ _ _ hx ov cnt, unfolded cp, unfolded sbq]])?›)
    apply (all ‹(match conclusion in "_ ∧ _" ⇒ ‹fail› ¦ _ ⇒ ‹use sl0 ls[unfolded sbq] mk[unfolded sbq] sm0 in ‹auto simp: small_def››)?›)
    apply (all ‹(elim conjE disjE exE; simp)›)
    apply (all ‹(blast; fail)?›)
    apply (all ‹(intro conjI impI)?›)
    apply (all ‹runs_to_vcg›)
    apply (all ‹(match conclusion in "open_types.ptr_valid _ _ _" ⇒ ‹rule LV; assumption›)?›)
    apply (all ‹(match conclusion in "heap_typing _ _ = _" ⇒ ‹blast›)?›)
    apply (all ‹(use sl0 ls[unfolded sbq] in ‹auto simp: small_def›)›)
    done
qed

section ‹Bookkeeping for the occurrence-list loop›

lemma aidx_sref:
  assumes e: "map s_ref (a_slots A') = map s_ref (a_slots A)"
  shows "aidx A' r = aidx A r" "arefs A' = arefs A"
proof -
  have l: "length (a_slots A') = length (a_slots A)" using e by (metis length_map)
  have n: "j < length (a_slots A) ⟹ s_ref (a_slots A' ! j) = s_ref (a_slots A ! j)" for j
    using e l by (metis nth_map)
  show "aidx A' r = aidx A r" unfolding aidx_def using l n by metis
  show "arefs A' = arefs A" unfolding arefs_def using e by (metis set_map)
qed

lemma rmk_sref:
  assumes "rmk ss ss' x"
  shows "map s_ref (a_slots (ar (sb ss'))) = map s_ref (a_slots (ar (sb ss)))"
proof -
  have m: "map s_ref (xs[i := free_slot (xs ! i)]) = map s_ref xs" for xs :: "aslot list" and i
    by (cases "i < length xs") (simp_all add: map_update free_slot_def list_update_beyond list_update_same_conv)
  show ?thesis using assms m
    by (auto simp: rmk_def remove_eff_def detach_eff_def Let_def mark_dirty_def aupd_def)
qed

lemma cpt_pk:
  assumes "pk q u t" "map s_ref (a_slots A') = map s_ref (a_slots A)"
  shows "cpt t (sar (bp q)) A' r = cpt u (sar (bp q)) A r"
  using assms aidx_sref(1)[OF assms(2)] by (simp add: pk_def cpt_def)

text ‹What the outer loop needs from one pass over the occurrence list.›
definition jrel :: "sst ⇒ sst ⇒ bool" where
  "jrel ss ss' ⟷ s_bwd_assigns ss' = s_bwd_assigns ss ∧ s_tmpunit ss' = s_tmpunit ss ∧
     s_subsumption_lim ss' = s_subsumption_lim ss ∧ s_use_simp ss' = s_use_simp ss ∧
     nv (sb ss') = nv (sb ss) ∧ lrn (sb ss') = lrn (sb ss) ∧ prefix (trail (sb ss)) (trail (sb ss')) ∧
     length (s_occ ss') = length (s_occ ss) ∧ map s_ref (a_slots (ar (sb ss'))) = map s_ref (a_slots (ar (sb ss))) ∧
     slits ss' ≤ slits ss ∧ (slits ss' = slits ss ⟶ s_queue ss' = s_queue ss) ∧
     set (s_queue ss') ⊆ set (s_queue ss) ∪ Collect (slive ss) ∧ (∀w. slive ss' w ⟶ slive ss w) ∧
     skeep ss ss' ∧ (slits ss' = slits ss ⟶ s_eheap ss' = s_eheap ss ∧ s_ntouched ss' = s_ntouched ss) ∧
     (qh (sb ss) = length (trail (sb ss)) ⟶ qh (sb ss') = length (trail (sb ss')))"

lemma jrel_refl[simp]: "jrel ss ss"
  by (simp add: jrel_def)

lemma jrel_trans: "jrel s1 s2 ⟹ jrel s2 s3 ⟹ jrel s1 s3"
  unfolding jrel_def
  apply (elim conjE, intro conjI)
  apply (all ‹(rule skeep_trans; assumption)?›)
  by (auto intro: prefix_order.order_trans)

lemma jrel_ukeep: "jrel ss ss' ⟹ ukeep ss' ss2 ⟹ ukeep ss ss2"
  unfolding jrel_def ukeep_def by (auto intro: skeep_trans)

lemma rmk_skeep:
  assumes rm: "rmk ss ss' x" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
  shows "skeep ss ss'"
proof -
  note W = simp_wfBD[OF w]
  obtain ss1 where r1: "rml (clits (sb ss) x) (nv (sb ss)) ss ss1" and e: "ss' = ss1⦇sb := remove_eff (sb ss) x⦈"
    using rm by (auto simp: rmk_def)
  have xR: "x ∈ set (cls (sb ss))" "x ∉ R" using xl slive_swfB[OF W(1)] by blast+
  note F = simp_wf_fullD[OF W(2)]
  have lo: "length (s_occ ss) = nv (sb ss)" using F(6,7,12) us by (simp add: qh0_def)
  have ok1: "rml_ok (clits (sb ss) x) (nv (sb ss)) ss ss1"
    by (rule rml_ok[OF r1]) (use swfB_live(5)[OF W(1) xR] lo in ‹auto simp: valid_lit_def›)
  then obtain N OC D HS IX where s1: "ss1 = ss⦇s_nocc := N, s_occ := OC, s_dirty_occ := D, s_eheap := HS, s_eix := IX⦈"
    unfolding rml_ok_def by (elim exE conjE) (rule that, assumption)
  show ?thesis by (simp add: e s1 skeep_def remove_eff_def detach_eff_def Let_def mark_dirty_def)
qed

lemma rmk_qh: "rmk ss ss' x ⟹ qh (sb ss') = qh (sb ss)"
  by (auto simp: rmk_def remove_eff_def detach_eff_def Let_def mark_dirty_def)

lemma jrel_rmk:
  assumes rm: "rmk ss ss' x" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and xl: "slive ss x"
    and sl: "slits ss' < slits ss"
  shows "jrel ss ss'"
  using rmk_props[OF rm w us xl] sl rmk_sref[OF rm] rmk_skeep[OF rm w us xl] rmk_qh[OF rm] by (simp add: jrel_def)

lemma jrel_strk:
  assumes sk: "strk ss ss' x l" and xl: "slive ss x"
  shows "jrel ss ss'"
proof -
  note S = sk[unfolded strk_def]
  have sl: "slive ss' w ⟹ slive ss w" for w
  proof -
    assume w: "slive ss' w"
    show "slive ss w"
    proof (cases "w = x")
      case True then show ?thesis using xl by simp
    next
      case False
      have "alive (ar (sb ss)) w" using S w by (auto simp: slive_def)
      then show ?thesis using S w False by blast
    qed
  qed
  show ?thesis using S sl xl by (auto simp: jrel_def)
qed

text ‹The processed clause ‹c› during the loop (multiset of literals ‹Kc›).›
definition cinv :: "sst ⇒ 32 word ⇒ int list ⇒ bool" where
  "cinv ss c Kc ⟷ c ∈ arefs (ar (sb ss)) ∧ alive (ar (sb ss)) c ∧ c_mark (cl (sb ss) c) = 0 ∧
     mset (clits (sb ss) c) = mset Kc ∧
     (slive ss c ∨ (c = s_tmpunit ss ∧ clits (sb ss) c ∈ set (units (trail (sb ss)))))"

lemma cinv_rmk:
  assumes ci: "cinv ss c Kc" and rm: "rmk ss ss' x" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
    and xl: "slive ss x" and xc: "x ≠ c"
  shows "cinv ss' c Kc"
  using ci rmk_props[OF rm w us xl] xc unfolding cinv_def by auto

lemma cinv_strk:
  assumes ci: "cinv ss c Kc" and sk: "strk ss ss' x l" and xc: "x ≠ c"
  shows "cinv ss' c Kc"
proof -
  note S = sk[unfolded strk_def]
  have al: "alive (ar (sb ss)) c" using ci by (simp add: cinv_def)
  have e: "alive (ar (sb ss')) c" "slive ss' c = slive ss c" "c_mark (cl (sb ss') c) = c_mark (cl (sb ss) c)"
    "mset (clits (sb ss') c) = mset (clits (sb ss) c)" using S al xc by metis+
  have u: "clits (sb ss) c ∈ set (units (trail (sb ss))) ⟹ clits (sb ss') c ∈ set (units (trail (sb ss')))"
  proof -
    assume "clits (sb ss) c ∈ set (units (trail (sb ss)))"
    then obtain l' where l': "clits (sb ss) c = [l']" "l' ∈ set (trail (sb ss))" by (auto simp: units_def)
    have "clits (sb ss') c = [l']" using e(4) l'(1) by simp
    moreover have "l' ∈ set (trail (sb ss'))" using S l'(2) by (metis prefix_def set_append UnI1)
    ultimately show ?thesis by (simp add: units_def)
  qed
  have ar: "arefs (ar (sb ss')) = arefs (ar (sb ss))" using S aidx_sref(2) by metis
  show ?thesis using ci e u ar S unfolding cinv_def by auto
qed

lemma cl_ok_mset: "mset A = mset B ⟹ cl_ok A = cl_ok B"
  unfolding cl_ok_def by (metis distinct_map mset_eq_setD mset_map mset_eq_imp_distinct_iff)

lemma cinv_use:
  assumes ci: "cinv ss c Kc" and ok: "cl_ok Kc" and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss"
  shows "¬ c_learnt (cl (sb ss) c)" "cl_ok (clits (sb ss) c)"
    "slive ss c ∨ clits (sb ss) c ∈ set (units (root (α (sb ss))))"
proof -
  note W = simp_wfBD[OF w]
  note S5 = swfBD(6)[OF W(1)]
  have X: "X = {s_tmpunit ss}" using simp_wf_fullD(1)[OF W(2)] us
    by (auto simp: qh0_def dest!: simp_wf_occD(1) simp_wfD(4))
  show "cl_ok (clits (sb ss) c)" using cl_ok_mset[of "clits (sb ss) c" Kc] ci ok by (simp add: cinv_def)
  show "¬ c_learnt (cl (sb ss) c)"
  proof (cases "slive ss c")
    case True
    then have "c ∈ set (cls (sb ss))" by (simp add: slive_def)
    then show ?thesis using S5 unfolding SW5_def by blast
  next
    case False
    then have "c ∈ X" using ci X by (simp add: cinv_def)
    then show ?thesis using S5 unfolding SW5_def by blast
  qed
  show "slive ss c ∨ clits (sb ss) c ∈ set (units (root (α (sb ss))))"
    using ci W(3) by (auto simp: cinv_def α_def rootlen_def)
qed

text ‹Caller cells (‹out›, ‹reference›) across an ‹nstep› naming only ‹out›.›
lemma cells_nstep:
  fixes out :: "8 word ptr" and refp :: "32 word ptr"
  assumes st: "nstep q (ptr_span out) t t'" and to: "∀a∈ptr_span out. heap_typing t' a = heap_typing t a"
    and rv: "root_ptr_valid (heap_typing t) refp" "ptr_span refp ∩ sr.ssfp t q = {}"
    and ov: "root_ptr_valid (heap_typing t) out" "ptr_span out ∩ sr.ssfp t q = {}"
  shows "root_ptr_valid (heap_typing t') refp" "ptr_span refp ∩ sr.ssfp t' q = {}" "heap_w32 t' refp = heap_w32 t refp"
    "root_ptr_valid (heap_typing t') out" "ptr_span out ∩ sr.ssfp t' q = {}"
    "∀a∈ptr_span refp ∪ ptr_span out. heap_typing t' a = heap_typing t a"
proof -
  have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(stack_byte)"
    by simp_all
  have y: "∀a∈ptr_span refp ∪ ptr_span out. a ∉ sr.ssfp t q ∧ fst (heap_typing t a) ∧ a ∉ stack_free (heap_typing t)"
    using root_cell_ok[OF rv(1) nsb(2)] root_cell_ok[OF ov(1) nsb(1)] rv(2) ov(2) by blast
  have A: "(ptr_span refp ∪ ptr_span out) ∩ sr.ssfp t' q = {} ∧
           (∀a∈(ptr_span refp ∪ ptr_span out) - ptr_span out. heap_typing t' a = heap_typing t a)"
    by (rule nstep_avoid[OF st y])
  have ro: "ptr_span refp ∩ ptr_span out = {}"
  proof -
    have pr1: "valid_root_footprint (heap_typing t) (ptr_val refp) (typ_uinfo_t TYPE(32 word))"
      using rv(1) by (simp add: root_ptr_valid_def)
    have pr2: "valid_root_footprint (heap_typing t) (ptr_val out) (typ_uinfo_t TYPE(8 word))"
      using ov(1) by (simp add: root_ptr_valid_def)
    have ne: "typ_uinfo_t TYPE(32 word) ≠ typ_uinfo_t TYPE(8 word)" by simp
    have "disjnt {ptr_val refp ..+ size_td (typ_uinfo_t TYPE(32 word))} {ptr_val out ..+ size_td (typ_uinfo_t TYPE(8 word))}"
      using valid_root_footprint_disjnt_or_eq[OF pr1 pr2] ne by blast
    then show ?thesis by (simp add: disjnt_def size_of_tag)
  qed
  show ty: "∀a∈ptr_span refp ∪ ptr_span out. heap_typing t' a = heap_typing t a" using A to by blast
  show "ptr_span refp ∩ sr.ssfp t' q = {}" "ptr_span out ∩ sr.ssfp t' q = {}" using A by blast+
  show "root_ptr_valid (heap_typing t') refp" by (rule root_ptr_valid_cong[OF rv(1)]) (use ty in simp)
  show "root_ptr_valid (heap_typing t') out" by (rule root_ptr_valid_cong[OF ov(1)]) (use ty in simp)
  obtain B where "lframe B t t'" "B ∩ ptr_span refp = {}"
    using nstep_out[OF st, of "ptr_span refp"] y ro by blast
  then show "heap_w32 t' refp = heap_w32 t refp" using lframe_w32 by (metis Int_commute)
qed

section ‹The occurrence-list loop (C lines 468-491)›

lemma bs_jloop_spec:
  fixes inz :: lifted_globals and out :: "8 word ptr" and refp :: "32 word ptr"
  assumes r: "sr.simp_rep u q ss" and k: "sskeep q inz u" and ed: "elim_fn_distinct"
    and w: "simp_wfB L B H F R X Z ss" and us: "s_use_simp ss" and Ld: "L = s_subsumption_lim ss"
    and ln: "lrn (sb ss) = []" and okc: "ok (sb ss)" and bt: "B ≤ length (trail (sb ss))" and SH: "str_hypN q L H F X Z" and RH: "rm_pk_hyp q L H F X Z"
    and RF: "rm_fp_hyp q L H F X Z" and RS: "rm_ss_hyp q L H F X Z"
    and ci: "cinv ss c Kc" and cok: "cl_ok Kc"
    and cp: "cpt u (sar (bp q)) (ar (sb ss)) c = cp"
    and bl: "b < length (s_occ ss)" and lp: "oref u (socc q) b = lp"
    and rf: "MsCRefVec_C.data_C (heap_MsCRefVec_C u lp) = refs"
    and rpv: "root_ptr_valid (heap_typing u) refp" "ptr_span refp ∩ sr.ssfp u q = {}" "heap_w32 u refp = c"
    and ov: "root_ptr_valid (heap_typing u) out" "ptr_span out ∩ sr.ssfp u q = {}"
    and cnt: "0 ≤ del" "0 ≤ sub" "del ≤ INT_MAX" "sub ≤ INT_MAX"
    and dm: "DM ⟹ set Kc = {lit_neg y} ∧ lit_var y = b ∧
               (∀w. slive ss w ∧ small L (sb ss) w ∧ y ∈ set (clits (sb ss) w) ⟶ w ∈ set (fst (s_occ ss ! b)))"
  shows "whileLoop (λ(del, j, sub) s. j < MsCRefVec_C.size_C (heap_MsCRefVec_C s lp))
           (bs_jbody q out (bp q) cp refp lp refs (int b) cn) (del, 0, sub) ∙ u
   ⦃λres t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
     ((∃d' j' s' ss' R'. res = Result (d', j', s') ∧ nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
         R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ jrel ss ss' ∧ cinv ss' c Kc ∧
         root_ptr_valid (heap_typing t) refp ∧ ptr_span refp ∩ sr.ssfp t q = {} ∧ heap_w32 t refp = c ∧
         root_ptr_valid (heap_typing t) out ∧ ptr_span out ∩ sr.ssfp t q = {} ∧
         0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ ss' = ss)) ∨
      (res = Exn (Inl (Inl 1)) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨
      (res = Exn (Inl (Inl 0)) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t))⦄"
proof -
  note OR = sr_simp_rep_occ[OF r]
  have bo: "b < osize u (socc q)" using occ_rep_len[OF OR] bl by simp
  define JI where "JI v t ⟷ (case v of (d', j, s') ⇒ ∃ss' R'. nstep q (ptr_span out) u t ∧ sr.simp_rep t q ss' ∧ pk q u t ∧
         R ⊆ R' ∧ simp_wfB L B H F R' X Z ss' ∧ ok (sb ss') ∧ jrel ss ss' ∧ cinv ss' c Kc ∧
         root_ptr_valid (heap_typing t) refp ∧ ptr_span refp ∩ sr.ssfp t q = {} ∧ heap_w32 t refp = c ∧
         root_ptr_valid (heap_typing t) out ∧ ptr_span out ∩ sr.ssfp t q = {} ∧
         0 ≤ d' ∧ d' ≤ INT_MAX ∧ 0 ≤ s' ∧ s' ≤ INT_MAX ∧ unat j ≤ length (fst (s_occ ss' ! b)) ∧
         (DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶
                    w ∈ set (drop (unat j) (fst (s_occ ss' ! b))))) ∧
         del + sub ≤ d' + s' ∧ (d' + s' = del + sub ⟶ ss' = ss))" for v :: "int × 64 word × int" and t
  define EI where "EI e t ⟷ (e = Inl (Inl 1) ∧ nstep q (ptr_span out) u t ∧ heap_w8 t out = 0 ∧ ¬ satisfiable F ∧
         (∃ss' R'. sr.simp_rep t q ss' ∧ simp_wf_full H F R' X Z (okF ss') ∧ ukeep ss ss')) ∨ (e = Inl (Inl 0) ∧ dfr q u t ∧ fstepG q (ptr_span out) u t)"
    for e :: "(8 word + 'a) + int × int × int" and t
  have size_t: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t lp)) = length (fst (s_occ ss' ! b))"
    "MsCRefVec_C.data_C (heap_MsCRefVec_C t lp) = refs" "oref t (socc q) b = lp"
    if rt: "sr.simp_rep t q ss'" and pt: "pk q u t" and jr: "jrel ss ss'" for t ss'
  proof -
    note OR' = sr_simp_rep_occ[OF rt]
    have e: "odata t (socc q) = odata u (socc q)" using pt by (simp add: pk_def)
    show ol: "oref t (socc q) b = lp" using e lp by simp
    have bl': "b < length (s_occ ss')" using jr bl by (simp add: jrel_def)
    show "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t lp)) = length (fst (s_occ ss' ! b))"
      using occ_rep_refs_size[OF OR' bl'] ol by simp
    show "MsCRefVec_C.data_C (heap_MsCRefVec_C t lp) = refs" using pt bo rf unfolding pk_def lp[symmetric] by simp
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where
            R="inv_image (less_than <*lex*> less_than)
                 (λ(v, t). (nat (2 * INT_MAX - fst v - snd (snd v)),
                            unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t lp)) - unat (fst (snd v))))" and
            I="λv t. sskeep q inz t ∧ (∀a∈ptr_span out. heap_typing t a = heap_typing u a) ∧
                     (∀b. v = Result b ⟶ JI b t) ∧ (∀e. v = Exn e ⟶ EI e t)"])
    subgoal by (simp add: wf_lex2)
    subgoal
      unfolding JI_def using r k cp w okc ci rpv ov cnt dm
      by (auto 0 3 intro!: exI[of _ ss] exI[of _ R] simp: nstep_refl)
    subgoal premises E for v t
    proof -
      obtain d' j s' where v: "v = (d', j, s')" by (cases v)
      have nc: "¬ j < MsCRefVec_C.size_C (heap_MsCRefVec_C t lp)" using E(1) v by simp
      obtain ss' R' where J: "nstep q (ptr_span out) u t" "sr.simp_rep t q ss'" "pk q u t"
         "R ⊆ R'" "simp_wfB L B H F R' X Z ss'" "ok (sb ss')" "jrel ss ss'" "cinv ss' c Kc"
         "root_ptr_valid (heap_typing t) refp" "ptr_span refp ∩ sr.ssfp t q = {}" "heap_w32 t refp = c"
         "root_ptr_valid (heap_typing t) out" "ptr_span out ∩ sr.ssfp t q = {}"
         "0 ≤ d'" "d' ≤ INT_MAX" "0 ≤ s'" "s' ≤ INT_MAX" "unat j ≤ length (fst (s_occ ss' ! b))"
         "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶
                    w ∈ set (drop (unat j) (fst (s_occ ss' ! b))))"
         "del + sub ≤ d' + s'" "d' + s' = del + sub ⟶ ss' = ss"
        using E(2) v unfolding JI_def by auto
      have "length (fst (s_occ ss' ! b)) ≤ unat j"
        using nc size_t(1)[OF J(2,3,7)] by (simp add: word_less_nat_alt)
      then have "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ⟶ y ∉ set (clits (sb ss') w))" using J(19) by auto
      then show ?thesis using E(2) J v by blast
    qed
    subgoal by (auto simp: EI_def)
    subgoal premises Bd for v t0
    proof -
      obtain d j s' where v: "v = (d, j, s')" by (cases v)
      have cond: "j < MsCRefVec_C.size_C (heap_MsCRefVec_C t0 lp)" using Bd(1) v by simp
      have kt0: "sskeep q inz t0" and ty0: "∀a∈ptr_span out. heap_typing t0 a = heap_typing u a" using Bd(2) by simp_all
      obtain ss' R' where J: "nstep q (ptr_span out) u t0" "sr.simp_rep t0 q ss'" "pk q u t0"
         "R ⊆ R'" "simp_wfB L B H F R' X Z ss'" "ok (sb ss')" "jrel ss ss'" "cinv ss' c Kc"
         "root_ptr_valid (heap_typing t0) refp" "ptr_span refp ∩ sr.ssfp t0 q = {}" "heap_w32 t0 refp = c"
         "root_ptr_valid (heap_typing t0) out" "ptr_span out ∩ sr.ssfp t0 q = {}"
         "0 ≤ d" "d ≤ INT_MAX" "0 ≤ s'" "s' ≤ INT_MAX" "unat j ≤ length (fst (s_occ ss' ! b))"
         "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶
                    w ∈ set (drop (unat j) (fst (s_occ ss' ! b))))"
         "del + sub ≤ d + s'" "d + s' = del + sub ⟶ ss' = ss"
        using Bd(2) v unfolding JI_def by auto
      note JR = J(7)[unfolded jrel_def]
      have us': "s_use_simp ss'" and Ld': "L = s_subsumption_lim ss'" and ln': "lrn (sb ss') = []"
        and bl': "b < length (s_occ ss')" using JR us Ld ln bl by simp_all
      have pf: "prefix (trail (sb ss)) (trail (sb ss'))" using JR by blast
      have bt': "B ≤ length (trail (sb ss'))" using bt pf by (auto simp: prefix_def)
      note CU = cinv_use[OF J(8) cok J(5) us']
      have ca': "c ∈ arefs (ar (sb ss'))" "alive (ar (sb ss')) c" "c_mark (cl (sb ss') c) = 0"
        "mset (clits (sb ss') c) = mset Kc" using J(8) by (simp_all add: cinv_def)
      have cp': "cpt t0 (sar (bp q)) (ar (sb ss')) c = cp" using cpt_pk[OF J(3)] JR cp by simp
      note SZ = size_t[OF J(2,3,7)]
      have jl: "unat j < length (fst (s_occ ss' ! b))" using cond SZ(1) by (simp add: word_less_nat_alt)
      have jm: "unat (j + 1) = Suc (unat j)"
      proof (rule unat_Suc2)
        show "j ≠ - 1" using cond unat_lt2p[of "MsCRefVec_C.size_C (heap_MsCRefVec_C t0 lp)"]
          by (auto simp: word_less_nat_alt unat_minus_one_word)
      qed
      define xs where "xs = fst (s_occ ss' ! b)"
      define x where "x = xs ! unat j"
      have dx: "distinct xs" using simp_wfB_occ(1)[OF J(5) us'] bl' by (auto simp: occ_inv_def occ_ok_def xs_def)
      have dS: "drop (unat j) xs = x # drop (Suc (unat j)) xs" using Cons_nth_drop_Suc[OF jl[folded xs_def]] by (simp add: x_def)
      have nsb: "typ_uinfo_t TYPE(8 word) ≠ typ_uinfo_t TYPE(stack_byte)" by simp
      have yo: "∀a∈ptr_span out. a ∉ sr.ssfp t0 q ∧ fst (heap_typing t0 a) ∧ a ∉ stack_free (heap_typing t0)"
        using root_cell_ok[OF J(12) nsb] J(13) by blast
      have DMc: "DM ⟹ set (clits (sb ss') c) = {lit_neg y} ∧ lit_var y = b"
        using dm ca'(4) by (metis set_mset_mset)
      note JB = bs_jbody_spec[OF J(2) kt0 ed J(5) us' Ld' ln' J(6) bt' SH RH RF RS ca'(1) CU(1,2,3) cp' bl' SZ(3) SZ(2) jl
                   J(9) J(11) J(12) J(13) J(14) J(16) J(15) J(17), of cn, folded xs_def, folded x_def]
      have Gc: "nstep q (ptr_span out) u t ∧ root_ptr_valid (heap_typing t) refp ∧ ptr_span refp ∩ sr.ssfp t q = {} ∧
                heap_w32 t refp = c ∧ root_ptr_valid (heap_typing t) out ∧ ptr_span out ∩ sr.ssfp t q = {}"
        if st: "nstep q (ptr_span out) t0 t" and to: "∀a∈ptr_span out. heap_typing t a = heap_typing t0 a" for t
        using cells_nstep[OF st to J(9,10,12,13)] nstep_trans[OF J(1) st yo] J(11) by simp
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF JB])
        subgoal premises P for res t
        proof -
          have kt: "sskeep q inz t" and tyt: "∀a∈ptr_span out. heap_typing t a = heap_typing t0 a" using P by simp_all
          have tyu: "∀a∈ptr_span out. heap_typing t a = heap_typing u a" using tyt ty0 by simp
          from P[THEN conjunct2, THEN conjunct2] show ?thesis
          proof (elim disjE exE conjE)
            assume "res = Exn (Inr (cn, d, s'))" "t = t0" "c_mark (cl (sb ss') c) ≠ 0"
            then show ?thesis using ca'(3) by simp
          next
            assume r1: "res = Result (d, j + 1, s')" and st: "nstep q (ptr_span out) t0 t" and rt: "sr.simp_rep t q ss'"
              and pk1: "pk q t0 t"
              and im: "slive ss' x ∧ small L (sb ss') x ∧ x ≠ c ⟶ ¬ set (clits (sb ss') c) ⊆ set (clits (sb ss') x) ∧
                        (∄l. sstr (clits (sb ss') c) (clits (sb ss') x) l)"
            note G = Gc[OF st tyt]
            have pk2: "pk q u t" by (rule pk_trans[OF J(3) pk1])
            have dm2: "DM ⟶ (∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶
                         w ∈ set (drop (unat (j + 1)) xs))"
            proof (intro impI allI)
              fix w assume D: DM and wr: "slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w)"
              have wd: "w ∈ set (drop (unat j) xs)" using J(19) D wr by (simp add: xs_def)
              have "w ≠ x"
              proof
                assume wx: "w = x"
                have xc: "x ≠ c"
                proof
                  assume "x = c"
                  then have "y ∈ {lit_neg y}" using wr wx DMc[OF D] by simp
                  then show False by (metis lit_neg_ne singletonD)
                qed
                have "sstr (clits (sb ss') c) (clits (sb ss') x) (lit_neg y)"
                  using DMc[OF D] wr wx by (auto simp: sstr_def)
                then show False using im wr wx xc by blast
              qed
              then show "w ∈ set (drop (unat (j + 1)) xs)" using wd dS jm by simp
            qed
            have ji: "JI (d, j + 1, s') t"
              unfolding JI_def prod.case apply (rule exI[of _ ss'], rule exI[of _ R']) using G rt pk2 J(4-8) J(14-17) J(20,21) jl jm dm2 by (auto simp: xs_def)
            have sz: "unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t lp)) = unat (MsCRefVec_C.size_C (heap_MsCRefVec_C t0 lp))"
              using size_t(1)[OF rt pk2 J(7)] SZ(1) by simp
            show ?thesis using r1 kt tyu ji sz jm jl SZ(1) by (simp add: xs_def)
          next
            fix ss'' assume r1: "res = Result (d, j + 1, s' + 1)" and st: "nstep q (ptr_span out) t0 t"
              and rt: "sr.simp_rep t q ss''" and pk1: "pk q t0 t" and xl: "slive ss' x" and xc: "x ≠ c"
              and rm: "rmk ss' ss'' x" and w2: "simp_wfB L B H F (insert x R') X Z ss''" and sl: "slits ss'' < slits ss'"
              and sb1: "s' + 1 ≤ INT_MAX"
            note G = Gc[OF st tyt]
            note RP = rmk_props[OF rm J(5) us' xl]
            have pk2: "pk q u t" by (rule pk_trans[OF J(3) pk1])
            have jr: "jrel ss ss''" by (rule jrel_trans[OF J(7) jrel_rmk[OF rm J(5) us' xl sl]])
            have xs2: "fst (s_occ ss'' ! b) = xs" using RP(2) bl' by (simp add: xs_def)
            have dm2: "DM ⟶ (∀w. slive ss'' w ∧ small L (sb ss'') w ∧ y ∈ set (clits (sb ss'') w) ⟶
                         w ∈ set (drop (unat (j + 1)) (fst (s_occ ss'' ! b))))"
            proof (intro impI allI)
              fix w assume D: DM and wr: "slive ss'' w ∧ small L (sb ss'') w ∧ y ∈ set (clits (sb ss'') w)"
              have w1: "slive ss' w" "w ≠ x" using RP(14) wr by simp_all
              have wa: "w ∈ arefs (ar (sb ss'))" using w1(1) by (simp add: slive_def alive_def)
              have ce: "clits (sb ss'') w = clits (sb ss') w" by (rule RP(17)[OF wa w1(2)])
              have "w ∈ set (drop (unat j) xs)" using J(19) D wr w1 ce by (simp add: xs_def small_def)
              then show "w ∈ set (drop (unat (j + 1)) (fst (s_occ ss'' ! b)))" using w1(2) dS jm xs2 by simp
            qed
            have ji: "JI (d, j + 1, s' + 1) t"
              unfolding JI_def prod.case apply (rule exI[of _ ss''], rule exI[of _ "insert x R'"]) using G rt pk2 J(4,6) w2 RP(11) jr cinv_rmk[OF J(8) rm J(5) us' xl xc] J(14-16) sb1
                jl jm dm2 xs2 J(20) by (auto simp: xs_def)
            have mlt: "nat (2 * INT_MAX - d - (s' + 1)) < nat (2 * INT_MAX - d - s')" using J(14-16) sb1 by (simp add: INT_MAX_def)
            show ?thesis using r1 kt tyu ji mlt by simp
          next
            fix l ss'' R'' assume r1: "res = Result (d + 1, if int (lit_var l) = int b then j else j + 1, s')"
              and xl: "slive ss' x" and xsm: "small L (sb ss') x" and xc: "x ≠ c"
              and ss: "sstr (clits (sb ss') c) (clits (sb ss') x) l"
              and st: "nstep q (ptr_span out) t0 t" and rt: "sr.simp_rep t q ss''" and pk1: "pk q t0 t"
              and RR: "R' ⊆ R''" and w2: "simp_wfB L B H F R'' X Z ss''" and o2: "ok (sb ss'')"
              and sk: "strk ss' ss'' x l" and db1: "d + 1 ≤ INT_MAX"
            note G = Gc[OF st tyt]
            have pk2: "pk q u t" by (rule pk_trans[OF J(3) pk1])
            have jr: "jrel ss ss''" by (rule jrel_trans[OF J(7) jrel_strk[OF sk xl]])
            let ?j' = "if lit_var l = b then unat j else Suc (unat j)"
            have uj: "unat (if int (lit_var l) = int b then j else j + 1) = ?j'" using jm by simp
            have xs2: "fst (s_occ ss'' ! b) = xs ∨ (b = lit_var l ∧ fst (s_occ ss'' ! b) = remove1 x xs)"
              using sk by (simp add: strk_def xs_def)
            have xin: "x ∈ set xs" using jl by (simp add: x_def xs_def)
            have bnd: "?j' ≤ length (fst (s_occ ss'' ! b))"
              using xs2 jl xin by (auto simp: xs_def length_remove1)
            have dm2: "DM ⟶ (∀w. slive ss'' w ∧ small L (sb ss'') w ∧ y ∈ set (clits (sb ss'') w) ⟶
                         w ∈ set (drop ?j' (fst (s_occ ss'' ! b))))"
            proof (intro impI)
              assume D: DM
              have ly: "y = lit_neg l" using ss DMc[OF D] by (auto simp: sstr_def)
              have inv: "∀w. slive ss' w ∧ small L (sb ss') w ∧ y ∈ set (clits (sb ss') w) ⟶ w ∈ set (drop (unat j) xs)"
                using J(19) D by (simp add: xs_def)
              show "∀w. slive ss'' w ∧ small L (sb ss'') w ∧ y ∈ set (clits (sb ss'') w) ⟶
                      w ∈ set (drop ?j' (fst (s_occ ss'' ! b)))"
                by (rule dinv_strk[OF inv sk ly xs_def refl jl[folded xs_def] x_def[symmetric] dx refl])
            qed
            have ji: "JI (d + 1, if int (lit_var l) = int b then j else j + 1, s') t"
              unfolding JI_def prod.case uj apply (rule exI[of _ ss''], rule exI[of _ R'']) using G rt pk2 J(4) RR w2 o2 jr cinv_strk[OF J(8) sk xc] J(14,16,17) db1
                bnd dm2 J(20) by auto
            have mlt: "nat (2 * INT_MAX - (d + 1) - s') < nat (2 * INT_MAX - d - s')" using J(14-17) db1 by (simp add: INT_MAX_def)
            show ?thesis using r1 kt tyu ji mlt by simp
          next
            fix ss2 R2 assume r1: "res = Exn (Inl (Inl 1))" and st: "nstep q (ptr_span out) t0 t" and h: "heap_w8 t out = 0"
              and ns: "¬ satisfiable F" and rt: "sr.simp_rep t q ss2" and wf: "simp_wf_full H F R2 X Z (okF ss2)"
              and uk: "ukeep ss' ss2"
            note G = Gc[OF st tyt]
            have uk2: "ukeep ss ss2" by (rule jrel_ukeep[OF J(7) uk])
            show ?thesis using r1 kt tyu G h ns rt wf uk2 by (auto simp: EI_def)
          next
            assume r1: "res = Exn (Inl (Inl 0))" and d1: "dfr q t0 t" and f1: "fstepG q (ptr_span out) t0 t"
            have "dfr q u t" by (rule dfr_nstep[OF J(1) ty0 d1])
            moreover have "fstepG q (ptr_span out) u t" by (rule fstepG_preS[OF J(1) yo f1 subset_refl])
            ultimately show ?thesis using r1 kt tyu by (auto simp: EI_def)
          qed
        qed
        done
    qed
    done
qed

end
