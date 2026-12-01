From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.spec Require Import QueueModel.
From CaDiCaLVerif.cadical Require Import BrickTac QueueProof StockQueueLinkProof StockQueueSearchProof StockQueueCallerProof
  StockScoreHeapProof StockScoreExchangeProof StockScoreShrinkProof StockScoreOrderProof
  StockScoreRemovalProof StockScoreSelectorProof StockDecisionDispatchProof StockSatisfiedProof StockRandomSequenceProof
  StockRandomScheduleMathProof StockRandomGeneratorProof StockRandomCandidateProof.

Open Scope Z_scope.

Section RandomDecision.
  Context `{Σ : cpp_logic} {σ : genv}.
  Context (this assumptions constraint trail values buffer : ptr).
  Context (qobj qstable qopts qrand qoptsstable qrandstable qoptsfocused qrandfocused
    qstats qconf qlim qlevel qa qab qae qc qcb qce
    qt qtb qte qp qassigned qustats qu qm qphase qoptslen qlen qoptsint qinterval
    qvals qvec qbuf qword qbits qproxy qseedopts qseed qdecstats qdecisions qcountstats : Qp).
  Context (stable : bool).
  Context (flag stable_flag focused_flag conflicts level nassumptions nconstraint
    ntrail propagated assigned unused max_var setting interval seed decisions : Z).
  Context (assignments words : list Z).

  Let O := (this |-> structR stock_internal_class qobj$m)%I.
  Let Stable := dispatch_stableR this qstable stable.
  Let General := stock_random_flagR this qopts qrand "randec" flag.
  Let StableFlag := stock_random_flagR this qoptsstable qrandstable "randecstable" stable_flag.
  Let FocusedFlag := stock_random_flagR this qoptsfocused qrandfocused "randecfocused" focused_flag.
  Let Conflicts := stock_random_conflictsR this qstats qconf conflicts.
  Let Limit n := stock_random_limitR this qlim 1 n.
  Let Level := stock_satisfied_intR this "level" qlevel level.
  Let Assumptions := stock_int_vector_fieldR this assumptions "assumptions" qa qab qae nassumptions.
  Let Constraint := stock_int_vector_fieldR this constraint "constraint" qc qcb qce nconstraint.
  Let Trail := stock_int_vector_fieldR this trail "trail" qt qtb qte ntrail.
  Let Propagated := stock_satisfied_propagatedR this qp propagated.
  Let Assigned := stock_satisfied_ulongR this "num_assigned" qassigned assigned.
  Let Unused := stock_satisfied_unusedR this qustats qu unused.
  Let MaxVar := stock_satisfied_intR this "max_var" qm max_var.
  Let Remaining n := stock_random_remainingR this 1 n.
  Let Phase n := stock_random_phaseR this qphase 1 n.
  Let LengthOpt := stock_random_flagR this qoptslen qlen "randeclength" setting.
  Let IntervalOpt := stock_random_flagR this qoptsint qinterval "randecint" interval.
  Let ValuePtr :=
    (this ,, @o_field σ (Field stock_internal_class (field_name.Id "vals")) |->
      primR (Tptr Tschar) qvals$m (Vptr values))%I.
  Let Values := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qobj qvals values)%I.
  Let Assignments := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I.
  Let Flags := stock_flags_tableR this buffer qvec qbuf qword qbits words.
  Let Seed := stock_random_seedR this qproxy qseedopts qseed seed.
  Let Decisions := stock_random_decisionsR this qdecstats qdecisions decisions.
  Let Count n := stock_random_countR this qcountstats n.

  Let SharedFields rem phase limit count :=
    (General ** StableFlag ** FocusedFlag ** Conflicts ** Limit limit **
     Level ** Assumptions ** Constraint ** Trail ** Propagated ** Assigned ** Unused ** MaxVar **
     Remaining rem ** Phase phase ** LengthOpt ** IntervalOpt ** stock_schedule_symbols **
     Flags ** Seed ** Decisions ** Count count)%I.
  Let Fields rem phase limit count := (SharedFields rem phase limit count ** ValuePtr ** Assignments)%I.
  Let State rem phase limit count := (O ** Stable ** Fields rem phase limit count)%I.

  Let ρ := Remp (Some this) None Tint.
  Let state := stock_rng_skip (stock_rng_wrap seed) decisions.
  Let selected (fuel : nat) chosen final :=
    Z.of_nat fuel <= stock_rng_word /\
    stock_random_search fuel state max_var assignments (stock_flags_index_unused words) =
      Some (chosen, final) /\
    1 <= chosen <= max_var /\ assignments !! Z.to_nat chosen = Some 0 /\
    stock_flags_index_unused words chosen = false.

  Local Lemma wp_stock_random_final_block rem phase limit count (Q : ptr -> epred) :
    int_bound seed ->
    0 <= decisions <= 9223372036854775807 -> 0 <= count < 9223372036854775807 ->
    0 < max_var <= 2147483647 ->
    (forall idx, 1 <= idx <= max_var -> exists value, assignments !! Z.to_nat idx = Some value) ->
    (forall idx, 1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
      exists bits, words !! Z.to_nat idx = Some bits /\ 0 <= bits <= 4294967295) ->
    (exists idx, 1 <= idx <= max_var /\ assignments !! Z.to_nat idx = Some 0 /\
      stock_flags_index_unused words idx = false) ->
    denoteModule stock_decision_tu ** denoteModule stock_caller_tu ** State rem phase limit count **
    (Forall (fuel : nat) (chosen final : Z) (rp : ptr),
      [| selected fuel chosen final |] -* State rem phase limit (count + 1) -*
      rp |-> primR Tint 1$m (Vint chosen) -* Q rp)
    |-- wp_block stock_decision_tu ρ stock_random_after_sequence (Kmeth Q).
  Proof using Type.
    intros Hseed Hdecisions Hcount Hmax Hcomplete Hwords Heligible.
    unfold State, Fields, SharedFields.
    iIntros "(#Hmod & #Hcaller & (HO & HS & (HG & HSF & HFF & HC & HL &
      Hlevel & HA & Hconstraint & HT & HProp & HAssigned & HUnused & HM &
      HR & HPhase & HLen & HInt & HSym & HFlags & HSeed & HDecisions & HCount) &
      HValues & HAssignments) & HK)".
    iAssert Values with "[HO HValues]" as "HV".
    { unfold Values, ValuePtr, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
    iApply (wp_stock_random_after_sequence ρ this values buffer
      qobj qproxy qseedopts qseed qdecstats qdecisions qcountstats qvals qm qvec qbuf qword qbits
      seed decisions count max_var assignments words (Kmeth Q)
      with "[$Hmod $Hcaller $HV $HAssignments $HM $HFlags $HSeed $HDecisions $HCount
             HS HG HSF HFF HC HL Hlevel HA Hconstraint HT HProp HAssigned HUnused HR HPhase HLen HInt HSym HK]");
      [reflexivity|reflexivity|exact Hseed|exact Hdecisions|exact Hcount|exact Hmax|
       exact Hcomplete|exact Hwords|exact Heligible|].
    iIntros (fuel chosen final rp Hrun) "HV HAssignments HM HFlags HSeed HDecisions HCount Hret".
    iEval (unfold Values, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
    iDestruct "HV" as "[HO HValues]".
    iApply Kmeth_val_ret.
    iApply ("HK" $! fuel chosen final rp with "[%] [-Hret] Hret"); [exact Hrun|iFrame].
  Qed.

  Let bit := if Z.eqb nconstraint 0 then 0 else 1.
  Let deep := bool_decide (level > nassumptions + bit).
  Let complete := stock_satisfied_result level nassumptions nconstraint assigned unused
    max_var propagated ntrail.
  Let mode limit :=
    stock_random_mode_enabled flag stable_flag focused_flag stable && negb (Z.ltb conflicts limit).
  Let select remaining limit :=
    mode limit && negb complete && negb (Z.eqb remaining 0 && deep).

  Let Ready remaining old_phase old_limit count length limit log_count log_phase : Prop :=
    is_Some (size_of σ Tint) /\
    0 <= level <= 2147483647 /\ 0 <= nassumptions /\ nassumptions + bit <= 2147483647 /\
    0 <= nconstraint <= 9223372036854775807 /\ 0 <= ntrail <= 9223372036854775807 /\
    0 <= propagated <= 18446744073709551615 /\ 0 <= assigned <= 18446744073709551615 /\
    0 <= unused <= 9223372036854775807 /\ assigned + unused <= 18446744073709551615 /\
    0 < max_var <= 2147483647 /\
    -9223372036854775808 <= conflicts <= 9223372036854775807 /\
    -9223372036854775808 <= old_limit <= 9223372036854775807 /\
    (select remaining old_limit = true ->
      int_bound seed /\ 0 <= decisions <= 9223372036854775807 /\ 0 <= count < 9223372036854775807 /\
      (forall idx, 1 <= idx <= max_var -> exists value, assignments !! Z.to_nat idx = Some value) /\
      (forall idx, 1 <= idx <= max_var -> assignments !! Z.to_nat idx = Some 0 ->
        exists bits, words !! Z.to_nat idx = Some bits /\ 0 <= bits <= 4294967295) /\
      (exists idx, 1 <= idx <= max_var /\ assignments !! Z.to_nat idx = Some 0 /\
        stock_flags_index_unused words idx = false)) /\
    (select remaining old_limit = true -> remaining = 0 ->
      0 <= old_phase < 9223372036854775807 /\ int_bound setting /\ int_bound interval /\
      0 <= length <= 4294967295 /\ -9223372036854775808 <= limit <= 9223372036854775807 /\
      stock_builtin_log_result (stock_schedule_of_int (old_phase + 1 + 10)) log_count /\
      stock_builtin_log_result (stock_schedule_of_int (old_phase + 1)) log_phase /\
      float_value.to_int (stock_schedule_length_double setting log_count) = Some length /\
      float_value.to_int (stock_schedule_interval_double conflicts
        (stock_schedule_delta_double (old_phase + 1) log_phase) interval) = Some limit).

  Theorem wp_stock_random_decision (remaining old_phase old_limit count length limit : Z)
      log_count log_phase (Q : ptr -> epred) :
    Ready remaining old_phase old_limit count length limit log_count log_phase ->
    denoteModule stock_decision_tu ** denoteModule stock_variable_tu ** denoteModule stock_caller_tu **
    State remaining old_phase old_limit count **
    (if select remaining old_limit then
       Forall (fuel : nat) (chosen final : Z) (rp : ptr), [| selected fuel chosen final |] -*
       State (if Z.eqb remaining 0 then length else remaining)
             (if Z.eqb remaining 0 then old_phase + 1 else old_phase)
             (if Z.eqb remaining 0 then limit else old_limit) (count + 1) -*
       rp |-> primR Tint 1$m (Vint chosen) -* Q rp
     else State remaining old_phase old_limit count -*
       Forall (rp : ptr), rp |-> primR Tint 1$m (Vint 0) -* Q rp)%I
    |-- wp_method stock_decision_tu stock_random_decision_ast [this] Q.
  Proof.
    intros (Hsize & Hlevel & Hassumptions & Hdepth & Hconstraint & Htrail & Hprop &
      Hassigned & Hunused & Hsum & Hmax & Hconflicts & HoldLimit & Hpick & Hschedule).
    assert (Hassumptions' : 0 <= nassumptions <= 9223372036854775807).
    { unfold bit in Hdepth. destruct (Z.eqb nconstraint 0); lia. }
    iIntros "(#Hmod & #Hvar & #Hcaller & HState & HK)".
    iEval (unfold State, Fields, SharedFields) in "HState".
    iDestruct "HState" as "(HO & HS & (HG & HSF & HFF & HC & HL &
      Hlevel & HA & Hconstraint & HT & HProp & HAssigned & HUnused & HM &
      HR & HPhase & HLen & HInt & HSym & HFlags & HSeed & HDecisions & HCount) &
      HValues & HAssignments)".
    iApply (wp_stock_random_options_and_limit this qobj qstable qopts qrand qoptsstable
      qrandstable qoptsfocused qrandfocused qstats qconf qlim 1 flag stable_flag focused_flag stable
      conflicts old_limit Q with "[$HO $HS $HG $HSF $HFF $HC $HL
      Hlevel HA Hconstraint HT HProp HAssigned HUnused HM HR HPhase HLen HInt HSym
      HValues HAssignments HFlags HSeed HDecisions HCount HK]");
      [exact Hconflicts|exact HoldLimit|].
    iIntros "(HO & HS & HG & HSF & HFF & HC & HL)".
    change (stock_random_mode_enabled flag stable_flag focused_flag stable &&
      negb (Z.ltb conflicts old_limit)) with (mode old_limit).
    destruct (mode old_limit) eqn:Hmode.
    2: { iEval (unfold select; rewrite Hmode /=) in "HK".
         iApply ("HK" with "[-]"). unfold State. iFrame. }
    iApply (wp_stock_random_satisfied_from_fields ρ this assumptions constraint trail
      qobj qlevel qa qab qae qc qcb qce qt qtb qte qp qassigned qustats qu qm
      level nassumptions nconstraint ntrail propagated assigned unused max_var Q with
      "[$Hmod $Hvar $HO $Hlevel $HA $Hconstraint $HT $HProp $HAssigned $HUnused $HM
        HS HG HSF HFF HC HL HR HPhase HLen HInt HSym HValues HAssignments HFlags
        HSeed HDecisions HCount HK]");
      [reflexivity|reflexivity|exact Hsize|exact Hlevel|exact Hassumptions'|exact Hconstraint|
       exact Htrail|exact Hprop|exact Hassigned|exact Hunused|exact Hsum|lia|].
    iIntros "(_ & HO & _ & _ & Hlevel & HA & Hconstraint & HT & HProp & HAssigned & HUnused & HM)".
    change (stock_satisfied_result level nassumptions nconstraint assigned unused max_var propagated ntrail)
      with complete.
    destruct complete eqn:Hcomplete.
    { iEval (unfold select; rewrite ?Hmode ?Hcomplete /=) in "HK".
      iApply ("HK" with "[-]"). unfold State. iFrame. }
    set (Extra := (Stable ** StableFlag ** FocusedFlag ** Trail ** Propagated ** Assigned ** Unused **
      MaxVar ** ValuePtr ** Assignments ** Flags ** Seed ** Decisions ** Count count)%I).
    iApply (wp_stock_random_sequence_scheduled ρ this assumptions constraint
      qobj qlevel qa qab qae qc qcb qce qopts qrand qoptslen qlen qoptsint qinterval
      qphase qstats qconf qlim flag old_phase conflicts setting interval remaining old_limit length limit
      log_count log_phase level nassumptions nconstraint Extra Q with "[-]");
      [reflexivity|reflexivity|exact Hsize|unfold int_bound; lia|exact Hassumptions|exact Hconstraint|
       exact Hdepth| |].
    - intros Hzero Hdeep.
      change (bool_decide (level > nassumptions + bit) = false) in Hdeep.
      assert (Hsel : select remaining old_limit = true).
      { unfold select, deep. rewrite ?Hmode ?Hcomplete Hzero Z.eqb_refl Hdeep. reflexivity. }
      assert (Hflag : flag <> 0).
      { unfold mode, stock_random_mode_enabled in Hmode.
        apply andb_true_iff in Hmode as [Hmode _].
        apply andb_true_iff in Hmode as [Hflag _]. apply negb_true_iff in Hflag. now apply Z.eqb_neq in Hflag. }
      destruct (Hschedule Hsel Hzero) as (Hp & Hset & Hi & Hlen & Hlim & Hlc & Hlp & Hcast & Hlimitcast).
      exact (conj Hflag (conj Hp (conj Hconflicts (conj Hset (conj Hi (conj Hlen
        (conj Hlim (conj Hlc (conj Hlp (conj Hcast Hlimitcast)))))))))).
    - iSplitR "HK".
      { unfold Extra. iFrame "HSym ∗". iFrame "#". }
      destruct (Z.eqb remaining 0) eqn:Hremaining.
      + destruct deep eqn:Hdeep; unfold deep, bit in Hdeep; rewrite Hdeep.
        * iEval (unfold select, deep, bit; rewrite ?Hmode ?Hcomplete ?Hremaining ?Hdeep /=) in "HK".
          iIntros "(_ & HO & HR & Hlevel & HA & Hconstraint & HG & HLen & HInt & HPhase & HC & HL & HSym & HE)".
          unfold Extra. iDestruct "HE" as "(HS & HSF & HFF & HT & HProp & HAssigned &
            HUnused & HM & HValues & HAssignments & HFlags & HSeed & HDecisions & HCount)".
          iApply ("HK" with "[-]"). unfold State. iFrame.
        * assert (Hsel : select remaining old_limit = true)
            by (unfold select, deep, bit; rewrite ?Hmode ?Hcomplete ?Hremaining ?Hdeep; reflexivity).
          iEval (rewrite ?Hsel ?Hremaining) in "HK".
          destruct (Hpick Hsel) as (Hseed & Hdecisions & Hcount & Hcells & Hwords & Heligible).
          iIntros "(_ & HO & HR & Hlevel & HA & Hconstraint & HG & HLen & HInt & HPhase & HC & HL & HSym & HE)".
          iApply (wp_stock_random_final_block length (old_phase + 1) limit count Q with "[-]");
            [exact Hseed|exact Hdecisions|exact Hcount|exact Hmax|exact Hcells|exact Hwords|exact Heligible|].
          unfold State, Extra. iDestruct "HE" as "(HS & HSF & HFF & HT & HProp & HAssigned &
            HUnused & HM & HValues & HAssignments & HFlags & HSeed & HDecisions & HCount)".
          iFrame "HSym ∗". iFrame "#".
      + assert (Hsel : select remaining old_limit = true)
          by (unfold select; rewrite ?Hmode ?Hcomplete ?Hremaining; reflexivity).
        iEval (rewrite ?Hsel ?Hremaining) in "HK".
        destruct (Hpick Hsel) as (Hseed & Hdecisions & Hcount & Hcells & Hwords & Heligible).
        iIntros "(_ & HO & HR & Hlevel & HA & Hconstraint & HG & HLen & HInt & HPhase & HC & HL & HSym & HE)".
        iApply (wp_stock_random_final_block remaining old_phase old_limit count Q with "[-]");
          [exact Hseed|exact Hdecisions|exact Hcount|exact Hmax|exact Hcells|exact Hwords|exact Heligible|].
        unfold State, Extra. iDestruct "HE" as "(HS & HSF & HFF & HT & HProp & HAssigned &
          HUnused & HM & HValues & HAssignments & HFlags & HSeed & HDecisions & HCount)".
        iFrame "HSym ∗". iFrame "#".
  Qed.

  Theorem wp_stock_decision_dispatch_with_random qscoreopt qscore score
      remaining old_phase old_limit count length limit log_count log_phase
      (Extra : mpred) (FallbackResult : Z -> mpred) (Q : ptr -> epred) :
    Ready remaining old_phase old_limit count length limit log_count log_phase ->
    let random := select remaining old_limit in
    let use_scores := andb (bool_decide (score <> 0)) stable in
    let Score := stock_score_optionR this qscoreopt qscore score in
    let Initial := Fields remaining old_phase old_limit count in
    let Selected value :=
      (Exists fuel : nat, Exists final : Z, [| selected fuel value final |] **
        State (if Z.eqb remaining 0 then length else remaining)
              (if Z.eqb remaining 0 then old_phase + 1 else old_phase)
              (if Z.eqb remaining 0 then limit else old_limit) (count + 1) ** Score ** Extra)%I in
    let Result value := if random then Selected value else FallbackResult value in
    (random = false -> use_scores = true ->
      State remaining old_phase old_limit count ** Score ** Extra
      |-- wp_method stock_decision_tu stock_score_selector_ast
          [this] (stock_decision_int_post FallbackResult)) ->
    (random = false -> use_scores = false ->
      State remaining old_phase old_limit count ** Score ** Extra
      |-- wp_method stock_decision_tu stock_selector_ast
          [this] (stock_decision_int_post FallbackResult)) ->
    denoteModule stock_decision_tu ** denoteModule stock_variable_tu ** denoteModule stock_caller_tu **
    State remaining old_phase old_limit count ** Score ** Extra **
    (Forall (rp : ptr) value, Result value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
    |-- wp_method stock_decision_tu stock_decision_dispatch_ast [this] Q.
  Proof.
    intros Hready random use_scores Score Initial Selected Result Hscores Hqueue.
    set (Input := (denoteModule stock_decision_tu ** denoteModule stock_variable_tu **
      denoteModule stock_caller_tu ** Stable ** Initial ** Score ** Extra)%I).
    set (Random := fun value =>
      if random then Selected value
      else ([| value = 0 |] ** State remaining old_phase old_limit count ** Score ** Extra)%I).
    set (Fallback := if random then False%I else (Initial ** Extra)%I).
    iIntros "(#Hmod & #Hvar & #Hcaller & (HO & Hstable & Hinitial) & Hscore & Hextra & HQ)".
    iApply (wp_stock_decision_dispatch_methods this qobj qscoreopt qscore qstable score stable
      stock_random_decision_ast Input Random Fallback Result Q with "[-]");
      [exact stock_random_decision_in_tu|reflexivity|eexists; reflexivity| | | | | |].
    - unfold Input. iIntros "(HO & #Hmod & #Hvar & #Hcaller & Hstable & Hinitial & Hscore & Hextra)".
      iApply (wp_stock_random_decision remaining old_phase old_limit count length limit
        log_count log_phase (stock_decision_int_post Random) with "[-]"); [exact Hready|].
      iAssert (State remaining old_phase old_limit count) with "[$HO $Hstable $Hinitial]" as "Hstate".
      iFrame "Hstate Hmod Hvar Hcaller".
      unfold Random. change (select remaining old_limit) with random.
      destruct random.
      + iIntros (fuel value final rp Hselect) "Hstate Hret".
        iExists value. iFrame "Hret". unfold Selected. iExists fuel, final.
        iFrame. done.
      + iIntros "Hstate". iIntros (rp) "Hret".
        iExists 0. iFrame. done.
    - intros value Hvalue. unfold Random, Result. destruct random; [done|].
      iIntros "(%Hzero & _)". contradiction.
    - unfold Random, Fallback. destruct random.
      + unfold Selected, selected. iIntros "(%fuel & %final & %Hselect & _)".
        exfalso. lia.
      + iIntros "(_ & (HO & Hstable & Hinitial) & Hscore & Hextra)".
        iFrame.
    - intros Huse. unfold Fallback, Result. destruct random eqn:Hrandom.
      + iIntros "(_ & _ & _ & [])".
      + iIntros "(HO & Hscore & Hstable & Hinitial & Hextra)".
        iApply Hscores; [reflexivity|exact Huse|iFrame].
    - intros Huse. unfold Fallback, Result. destruct random eqn:Hrandom.
      + iIntros "(_ & _ & _ & [])".
      + iIntros "(HO & Hscore & Hstable & Hinitial & Hextra)".
        iApply Hqueue; [reflexivity|exact Huse|iFrame].
    - unfold Input. iFrame "Hstable Hinitial Hscore Hextra HO HQ". iFrame "#".
  Qed.

  Section NativeFallbacks.
    Context (qscoreopt qscore : Qp) (score : Z).
    Context (remaining old_phase old_limit count : Z).
    Context (scores_buf array positions : ptr).
    Context (qh qo qi qstab qbegin qptr qs qb qcapacity qe qps qpb qpe : Qp).
    Context (scores : list stock_score_double) (items slots : list Z) (capacity : Z) (sz : N).
    Context (links stamp_buffer : ptr) (qsearchedstats : Qp).
    Context (link_table : list QueueModel.LinkState) (stamps : list Z).
    Context (queue : QueueModel.QueueState) (chosen stamp searched : Z) (skipped : nat).

    Let use_scores := andb (bool_decide (score <> 0)) stable.
    Let Score := stock_score_optionR this qscoreopt qscore score.
    Let Initial := State remaining old_phase old_limit count.
    Let Heap := stock_scores_address this.
    Let Array := stock_score_array_address Heap.
    Let HeapTables nodes index := stock_score_heap_tablesR Heap array positions qh qs qb 1 qps qpb qpe nodes index.
    Let Stab := stock_score_stabR (stock_heap_order_address Heap) this scores_buf qo qi qstab qbegin qptr.
    Let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I.
    Let Capacity := stock_vector_capacity_endR Array (array .[ Tuint ! capacity ]) qcapacity qe.
    Let Invalid := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I.
    Let HeapState nodes index :=
      (denoteModule stock_caller_tu ** stock_swap_entry ** stock_vector_pop_symbols Array **
       HeapTables nodes index ** Stab ** Scores ** Capacity ** Invalid)%I.

    Let QueueLinks := this ,, @o_field σ (Field stock_internal_class (field_name.Id "links")).
    Let QueueState s total :=
      (denoteModule cadical_core_cpp.source ** denoteModule stock_caller_tu **
       stock_queue_address this |-> cadical_queueR 1 s **
       QueueLinks |-> link_vec_bufferR 1 1 links **
       links |-> arrayR link_type queue_linkR link_table **
       stock_selector_stampsR this stamp_buffer 1 1 (1$m) stamps **
       stock_selector_statsR this qsearchedstats total)%I.
    Let QueueAfter := stock_selector_after_cursor queue chosen stamp (Z.of_nat skipped).

    Let Fallback := if use_scores then HeapState items slots else QueueState queue searched.
    Let HeapResult value :=
      (Exists nodes index,
        [| stock_evsids_run (length items) scores assignments items slots = Some (value, nodes, index) /\
           assignments !! Z.to_nat value = Some 0 /\ stock_score_inverse nodes index /\
           stock_heap_scored_items scores nodes /\
           (length nodes <= length items)%nat /\ length index = length slots |] **
        HeapState nodes index ** stock_evsids_freed array (length nodes) (length items))%I.
    Let QueueResult value :=
      ([| value = chosen |] ** QueueState QueueAfter (searched + Z.of_nat skipped))%I.
    Let FallbackResult value := (Initial ** Score **
      if use_scores then HeapResult value else QueueResult value)%I.

    Local Lemma wp_stock_dispatch_evsids :
      use_scores = true ->
      size_of σ Tuint = Some sz -> (0 < sz)%N ->
      Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
      0 <= capacity <= 9223372036854775807 ->
      stock_score_inverse items slots -> stock_heap_scored_items scores items ->
      stock_evsids_covered assignments items -> stock_evsids_available assignments items ->
      Initial ** Score ** Fallback |--
        wp_method stock_decision_tu stock_score_selector_ast [this] (stock_decision_int_post FallbackResult).
    Proof.
      intros Huse Hsize Hpositive Hitems Hslots Hcapacity Hinv Hscored Hcovered Havail.
      unfold Initial, State, Fields, Fallback, HeapState. rewrite Huse.
      iIntros "((HO & Hstable & Hshared & Hptr & HA) & Hscore &
        (#Hmod & #Hswap & #Hsymbols & Hheap & Hstab & Hscores & Hcap & Hinvalid))".
      iAssert Values with "[HO Hptr]" as "HV".
      { unfold Values, ValuePtr, indexed_bufferR. rewrite _at_sep _at_offsetR. iFrame. }
      iApply (wp_stock_evsids_selector this scores_buf array positions values
        qobj qh qo qi qstab qbegin qptr qs qb qcapacity qe qps qpb qpe qvals
        scores assignments items slots capacity sz (stock_decision_int_post FallbackResult)
        with "[$Hmod $Hswap $Hsymbols $HV $HA $Hheap $Hstab $Hscores $Hcap $Hinvalid Hstable Hshared Hscore]");
        [exact Hsize|exact Hpositive|exact Hitems|exact Hslots|exact Hcapacity|
         exact Hinv|exact Hscored|exact Hcovered|exact Havail|].
      iIntros (rp value nodes index Hrun Hzero Hinv' Hscored' Hextent)
        "HV HA Hheap Hstab Hscores Hcap Hinvalid Hfreed Hret".
      iEval (unfold Values, indexed_bufferR; rewrite _at_sep _at_offsetR) in "HV".
      iDestruct "HV" as "[HO Hptr]".
      iExists value. iFrame "Hret".
      unfold FallbackResult, Initial, State, Fields. rewrite Huse.
      iFrame "HO Hstable Hshared Hptr HA Hscore".
      unfold HeapResult. iExists nodes, index. iFrame "Hfreed".
      iSplitR; [iPureIntro; tauto|].
      unfold HeapState. iFrame "#∗".
    Qed.

    Local Lemma wp_stock_dispatch_vmtf :
      use_scores = false ->
      stock_queue_path assignments link_table (QueueModel.q_unassigned queue) skipped chosen ->
      Z.of_nat (length assignments) <= 2147483648 ->
      0 <= searched -> searched + Z.of_nat skipped <= 9223372036854775807 ->
      (skipped <> 0%nat -> stamps !! Z.to_nat chosen = Some stamp) ->
      Initial ** Score ** Fallback |--
        wp_method stock_decision_tu stock_selector_ast [this] (stock_decision_int_post FallbackResult).
    Proof.
      intros Huse Hpath Hwidth Htotal Hsum Hstamp.
      unfold Initial, State, Fields, Fallback, QueueState. rewrite Huse.
      iIntros "((HO & Hstable & Hshared & Hptr & HA) & Hscore &
        (#Hcore & #Hmod & Hqueue & Hlinks & Hlinktable & Hstamps & Hstats))".
      iApply (wp_stock_selector_shared this values links stamp_buffer qobj qvals qsearchedstats
        assignments link_table stamps queue chosen skipped stamp searched (stock_decision_int_post FallbackResult)
        with "[$Hcore $Hmod HO Hptr HA Hqueue Hlinks Hlinktable Hstamps Hstats Hstable Hshared Hscore]");
        [exact Hpath|exact Hwidth|exact Htotal|exact Hsum|exact Hstamp|].
      iSplitL "HO Hptr HA Hqueue Hlinks Hlinktable Hstamps Hstats".
      { unfold stock_selector_shared_memoryR, stock_selector_tables, QueueLinks, ValuePtr, Assignments. iFrame. }
      iIntros (rp) "HV Hret".
      iEval (unfold stock_selector_shared_memoryR, stock_selector_tables) in "HV".
      iDestruct "HV" as "(HO & Hqueue & (Hptr & Hlinks & HA & Hlinktable) & Hstamps & Hstats)".
      iExists chosen. iFrame "Hret".
      unfold FallbackResult, Initial, State, Fields. rewrite Huse.
      iFrame "HO Hstable Hshared Hptr HA Hscore".
      unfold QueueResult, QueueState, QueueAfter. iFrame "#∗". done.
    Qed.

    (** Each selector is applied to its original data structures, with
        shared solver fields threaded across the call boundaries. *)
    Theorem wp_stock_native_decision_dispatch scheduled_length limit log_count log_phase (Q : ptr -> epred) :
      Ready remaining old_phase old_limit count scheduled_length limit log_count log_phase ->
      (select remaining old_limit = false -> use_scores = true ->
        size_of σ Tuint = Some sz /\ (0 < sz)%N /\
        Z.of_nat (length items) <= 4294967295 /\ Z.of_nat (length slots) <= 4294967296 /\
        0 <= capacity <= 9223372036854775807 /\
        stock_score_inverse items slots /\ stock_heap_scored_items scores items /\
        stock_evsids_covered assignments items /\ stock_evsids_available assignments items) ->
      (select remaining old_limit = false -> use_scores = false ->
        stock_queue_path assignments link_table (QueueModel.q_unassigned queue) skipped chosen /\
        Z.of_nat (length assignments) <= 2147483648 /\
        0 <= searched /\ searched + Z.of_nat skipped <= 9223372036854775807 /\
        (skipped <> 0%nat -> stamps !! Z.to_nat chosen = Some stamp)) ->
      let Result value :=
        if select remaining old_limit then
          (Exists fuel : nat, Exists final : Z, [| selected fuel value final |] **
            State (if Z.eqb remaining 0 then scheduled_length else remaining)
                  (if Z.eqb remaining 0 then old_phase + 1 else old_phase)
                  (if Z.eqb remaining 0 then limit else old_limit) (count + 1) ** Score ** Fallback)%I
        else FallbackResult value in
      denoteModule stock_decision_tu ** denoteModule stock_variable_tu ** denoteModule stock_caller_tu **
      Initial ** Score ** Fallback **
      (Forall (rp : ptr) value, Result value -* rp |-> primR Tint 1$m (Vint value) -* Q rp)
      |-- wp_method stock_decision_tu stock_decision_dispatch_ast [this] Q.
    Proof.
      intros Hready Hevsids Hvmtf Result.
      iIntros "H".
      iApply (wp_stock_decision_dispatch_with_random qscoreopt qscore score remaining old_phase old_limit count
        scheduled_length limit log_count log_phase Fallback FallbackResult Q with "H"); [exact Hready| |].
      - intros Hrandom Huse.
        destruct (Hevsids Hrandom Huse) as (Hsize & Hpositive & Hitems & Hslots &
          Hcapacity & Hinv & Hscored & Hcovered & Havail).
        apply wp_stock_dispatch_evsids; assumption.
      - intros Hrandom Huse.
        destruct (Hvmtf Hrandom Huse) as (Hpath & Hwidth & Htotal & Hsum & Hstamp).
        apply wp_stock_dispatch_vmtf; assumption.
    Qed.
  End NativeFallbacks.
End RandomDecision.
