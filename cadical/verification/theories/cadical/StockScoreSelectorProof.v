From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.cadical Require Import BrickTac VarWatchProof StockQueueSearchProof StockQueueCallerProof
  StockScoreHeapProof StockScoreShrinkProof StockScoreExchangeProof StockScoreOrderProof StockScoreRemovalProof.

Open Scope Z_scope.

Local Definition stock_evsids_pop_this := Ethis (Tptr (Tnamed stock_internal_class)).
Local Definition stock_evsids_pop_heap :=
  Emember true stock_evsids_pop_this (field_name.Id "scores") false (Tnamed stock_score_heap_class).
Local Definition stock_evsids_pop_call :=
  Emember_call false
    (inl (stock_heap_pop_name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tuint [])))
    stock_evsids_pop_heap [].
Definition stock_evsids_pop :=
  Sexpr (Eexplicit_cast cast_style.c Tvoid (Ecast C2void stock_evsids_pop_call)).

Lemma stock_evsids_pop_in_selector :
  match stock_score_selector_ast.(m_body) with
  | Some (UserDefined (Sseq [_; Sfor _ _ _ _ (Sseq [_; _; pop]); _; _])) => Some pop
  | _ => None
  end = Some stock_evsids_pop.
Proof. vm_compute. reflexivity. Qed.

Section EVSIDSPop.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The exact cast-to-void call on Internal::scores uses the verified
      native heap removal, with the comparator referring to this Internal. *)
  Theorem wp_stock_evsids_pop ρ (this scores_buf array positions : ptr)
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe
      (scores : list stock_score_double) (rest slots : list Z) root capacity sz ss (K : Kpred) :
    _this ρ = this -> size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length (root :: rest)) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    stock_score_inverse (root :: rest) slots -> stock_heap_scored_items scores (root :: rest) ->
    let Heap := stock_scores_address this in
    let V := stock_score_array_address Heap in
    let H := stock_score_heap_tablesR Heap array positions qh qs qb 1 qps qpb qpe in
    let I := (this |-> structR stock_internal_class qobj$m)%I in
    let S := stock_score_stabR (stock_heap_order_address Heap) this scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    let Final := stock_heap_pop_result scores root rest slots in
    let FI := fst Final in
    let FS := snd Final in
    stock_swap_entry ** stock_vector_pop_symbols V ** I ** H (root :: rest) slots ** S ** Scores ** Cap ** G **
    ([| stock_score_inverse FI FS |] -* [| stock_heap_scored_items scores FI |] -*
      [| length FI = length rest /\ length FS = length slots |] -*
      I -* H FI FS -* S -* Scores -* Cap -* G -* array .[ Tuint ! Z.of_nat (length rest) ] |-> tblockR Tuint 1$m -*
      wp_block stock_decision_tu ρ ss K)
    |-- wp_block stock_decision_tu ρ (stock_evsids_pop :: ss) K.
  Proof.
    intros Hthis Hsize Hpositive Hlen Hslen Hcapacity Hinv Hscored Heap V H I S Scores Cap G Final FI FS.
    iIntros "(Hswap & Hsym & HI & Htable & HS & Hscores & Hcap & HG & HK)".
    iAssert (denoteModule stock_decision_tu) as "#Hmod".
    { iDestruct "Hsym" as "(#Hmod & _)". iExact "Hmod". }
    rewrite (wp_block_unfold stock_decision_tu ρ (stock_evsids_pop :: ss) K).
    iModIntro. iNext. iModIntro. iApply wp_expr. iNext.
    unfold wp_discard, stock_evsids_pop.
    cbn [valcat_of type_of is_value_type]. iApply wp_operand_explicit_cast. iApply wp_operand_cast_tovoid.
    unfold wp_discard, stock_evsids_pop_call. cbn [valcat_of type_of is_value_type].
    iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    iApply wp_glval_lval; [reflexivity|].
    unfold stock_evsids_pop_heap, stock_evsids_pop_this. iApply wp_lval_member; [reflexivity|].
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this qobj false
      with "[$HI Hswap Hsym Htable HS Hscores Hcap HG HK]"); [exact Hthis|].
    iIntros "HI". cbn [read_decl erase_qualifiers].
    iDestruct "Htable" as "(Hheap & HA & HV & Hitems & Hslots)".
    iDestruct (structR_reference_to with "Hheap") as "#Href".
    iSplitR; [iExact "Href"|]. unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu stock_heap_pop_name stock_heap_pop_ast
      stock_score_heap_class Tuint [] [Heap]
      with "[$Hmod Hswap Hsym HI Hheap HA HV Hitems Hslots HS Hscores Hcap HG HK]");
      [exact stock_heap_pop_in_tu|reflexivity|eexists; reflexivity|].
    iApply (wp_stock_heap_pop_nonempty Heap this scores_buf array positions
      qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe scores rest slots root capacity sz
      with "[$Hswap $Hsym $HS $Hscores $Hcap $HG Hheap HA HV Hitems Hslots HI HK]");
      [exact Hsize|exact Hpositive|exact Hlen|exact Hslen|exact Hcapacity|exact Hinv|exact Hscored|].
    iSplitL "Hheap HA HV Hitems Hslots"; [unfold H, stock_score_heap_tablesR; iFrame|].
    iIntros (rp Hout Hcoverage Hlength) "Htable HS Hscores Hcap HG Hblock Hret".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint root). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hret". iFrame "Hret".
    iApply (ft_nop_seq stock_decision_tu _ _ (ft_nop_id stock_decision_tu) (ft_nop_id stock_decision_tu)).
    iApply wp_block_fupd_mono.
    iApply ("HK" with "[%] [%] [%] HI Htable HS Hscores Hcap HG Hblock"); assumption.
  Qed.
End EVSIDSPop.

Definition stock_evsids_body :=
  Sseq [stock_score_selector_peek; stock_score_selector_break; stock_evsids_pop].

Lemma stock_evsids_body_in_selector :
  match stock_score_selector_ast.(m_body) with
  | Some (UserDefined (Sseq [_; Sfor _ _ _ _ body; _; _])) => Some body
  | _ => None
  end = Some stock_evsids_body.
Proof. vm_compute. reflexivity. Qed.

Section EVSIDSIteration.
  Context `{Σ : cpp_logic} {σ : genv}.

  (** The stable selector returns to its loop with the verified pop
      result exactly when the old root was assigned. An unassigned
      root leaves the heap untouched and exits through break. *)
  Theorem wp_stock_evsids_iteration ρ (this pres scores_buf array positions values : ptr)
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe qv qa
      (scores : list stock_score_double) (rest slots : list Z) root assigned old capacity sz (K : Kpred) :
    _this ρ = this -> _local ρ "res" = pres -> size_of σ Tuint = Some sz -> (0 < sz)%N ->
    0 <= root <= 2147483647 -> Z.of_nat (length (root :: rest)) <= 4294967295 ->
    Z.of_nat (length slots) <= 4294967296 -> 0 <= capacity <= 9223372036854775807 ->
    stock_score_inverse (root :: rest) slots -> stock_heap_scored_items scores (root :: rest) ->
    let Heap := stock_scores_address this in
    let V := stock_score_array_address Heap in
    let H := stock_score_heap_tablesR Heap array positions qh qs qb 1 qps qpb qpe in
    let A := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qobj qv values)%I in
    let Byte := (values .[ Tschar ! root ] |-> primR Tschar qa$m (Vint assigned))%I in
    let Res z := (pres |-> primR Tint 1$m (Vint z))%I in
    let S := stock_score_stabR (stock_heap_order_address Heap) this scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    let keep := Z.eqb assigned 0 in
    let final := if keep then (root :: rest, slots) else stock_heap_pop_result scores root rest slots in
    let FI := fst final in
    let FS := snd final in
    let Freed := if keep then emp%I else (array .[ Tuint ! Z.of_nat (length rest) ] |-> tblockR Tuint 1$m)%I in
    denoteModule stock_caller_tu ** stock_swap_entry ** stock_vector_pop_symbols V **
    A ** Byte ** Res old ** H (root :: rest) slots ** S ** Scores ** Cap ** G **
    ([| stock_score_inverse FI FS |] -* [| stock_heap_scored_items scores FI |] -*
      [| length FI = (if keep then length (root :: rest) else length rest) /\
         length FS = length slots |] -*
      A -* Byte -* Res root -* H FI FS -* S -* Scores -* Cap -* G -* Freed -*
      K (if keep then Break else Normal))
    |-- wp stock_decision_tu ρ stock_evsids_body K.
  Proof.
    intros Hthis Hres Hsize Hpositive Hroot Hlen Hslen Hcapacity Hinv Hscored
      Heap V H A Byte Res S Scores Cap G keep final FI FS Freed.
    assert (Hfirst : (root :: rest) !! 0%nat = Some root) by reflexivity.
    iIntros "(#Hcaller & Hswap & Hsym & HA & Hbyte & Hres & (Hheap & [HV Hend] & Hpos & Hitems & Hslots) & HS & Hscores & Hcap & HG & HQ)".
    iAssert (denoteModule stock_decision_tu) as "#Hmod".
    { iDestruct "Hsym" as "(#Hmod & _)". iExact "Hmod". }
    iDestruct (stock_score_array_cell with "Hitems") as "[Hroot Hbuild]"; [exact Hfirst|].
    unfold stock_evsids_body. iApply wp_seq.
    iApply (wp_stock_score_selector_peek _ this pres array values qobj qh qs qb 1 qv qa old root assigned
      with "[$Hmod $Hcaller $HA $Hbyte $Hres Hheap HV Hroot Hend Hpos Hslots Hbuild Hswap Hsym HS Hscores Hcap HG HQ]");
      [exact Hthis|exact Hres|exact Hroot|].
    iSplitL "Hheap HV Hroot"; [unfold stock_score_heap_rootR, score_cell; iFrame|].
    iIntros "HA Hbyte (Hheap & HV & Hroot) Hres".
    iDestruct ("Hbuild" $! root with "Hroot") as "Hitems".
    iEval (rewrite (list_insert_id _ _ _ Hfirst)) in "Hitems".
    iAssert (H (root :: rest) slots) with "[Hheap HV Hend Hpos Hitems Hslots]" as "Htable".
    { unfold H, stock_score_heap_tablesR, stock_score_vector_extentR. iFrame. }
    destruct (Z.eqb assigned 0) eqn:Hkeep.
    - iApply ("HQ" with "[%] [%] [] HA Hbyte Hres Htable HS Hscores Hcap HG []");
        [exact Hinv|exact Hscored|iPureIntro; auto|done].
    - iEval (unfold A, indexed_bufferR; rewrite _at_sep) in "HA".
      iDestruct "HA" as "[HI Hvalptr]".
      iApply (wp_stock_evsids_pop _ this scores_buf array positions
        qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe scores rest slots root capacity sz
        with "[$Hswap $Hsym $HI $Htable $HS $Hscores $Hcap $HG Hvalptr Hbyte Hres HQ]");
        [exact Hthis|exact Hsize|exact Hpositive|exact Hlen|exact Hslen|exact Hcapacity|
         exact Hinv|exact Hscored|].
      iIntros (Hinverse Hcoverage Hlength) "HI Htable HS Hscores Hcap HG Hblock".
      iApply wp_block_nil.
      iApply ("HQ" with "[%] [%] [%] [HI Hvalptr] Hbyte Hres Htable HS Hscores Hcap HG Hblock");
        [exact Hinverse|exact Hcoverage|exact Hlength|].
      unfold A, indexed_bufferR. rewrite _at_sep. iFrame.
  Qed.
End EVSIDSIteration.

Fixpoint stock_evsids_run fuel (scores : list stock_score_double)
    (assignments items slots : list Z) : option (Z * list Z * list Z) :=
  match fuel, items with
  | S fuel', root :: rest =>
    match assignments !! Z.to_nat root with
    | Some value =>
      if Z.eqb value 0 then Some (root, items, slots)
      else
        let next := stock_heap_pop_result scores root rest slots in
        stock_evsids_run fuel' scores assignments next.1 next.2
    | None => None
    end
  | _, _ => None
  end.

Definition stock_evsids_covered (assignments items : list Z) : Prop :=
  forall elem, elem ∈ items ->
    0 <= elem <= 2147483647 /\ is_Some (assignments !! Z.to_nat elem).

Definition stock_evsids_available (assignments items : list Z) : Prop :=
  exists elem, elem ∈ items /\ assignments !! Z.to_nat elem = Some 0.

Lemma stock_evsids_pop_preserves_candidates scores assignments root rest slots value :
  stock_evsids_covered assignments (root :: rest) ->
  stock_evsids_available assignments (root :: rest) ->
  assignments !! Z.to_nat root = Some value -> value <> 0 ->
  stock_evsids_covered assignments (stock_heap_pop_result scores root rest slots).1 /\
  stock_evsids_available assignments (stock_heap_pop_result scores root rest slots).1.
Proof.
  intros Hcovered (elem & Hin & Helem) Hroot Hnonzero. split.
  - intros candidate Hcandidate. apply Hcovered.
    eapply stock_heap_pop_members_subset; exact Hcandidate.
  - exists elem. split; [|exact Helem].
    assert (elem <> root) by (intros ->; congruence).
    now apply stock_heap_pop_keeps_other_members.
Qed.

Lemma stock_evsids_run_selected_root fuel scores assignments items slots chosen result result_slots :
  stock_evsids_run fuel scores assignments items slots = Some (chosen, result, result_slots) ->
  result !! 0%nat = Some chosen /\ assignments !! Z.to_nat chosen = Some 0.
Proof.
  revert items slots. induction fuel as [|fuel IH]; intros [|root rest] slots Hrun;
    cbn [stock_evsids_run] in Hrun; try discriminate.
  destruct (assignments !! Z.to_nat root) as [value|] eqn:Hvalue; [|discriminate].
  destruct (Z.eqb value 0) eqn:Hkeep; [|eapply IH; exact Hrun].
  injection Hrun as <- <- <-.
  apply Z.eqb_eq in Hkeep as ->. split; [reflexivity|exact Hvalue].
Qed.

Lemma stock_evsids_run_preserves_unassigned fuel scores assignments items slots chosen result result_slots elem :
  assignments !! Z.to_nat elem = Some 0 ->
  stock_evsids_run fuel scores assignments items slots = Some (chosen, result, result_slots) ->
  elem ∈ result <-> elem ∈ items.
Proof.
  intros Helem. revert items slots.
  induction fuel as [|fuel IH]; intros [|root rest] slots Hrun;
    cbn [stock_evsids_run] in Hrun; try discriminate.
  destruct (assignments !! Z.to_nat root) as [value|] eqn:Hvalue; [|discriminate].
  destruct (Z.eqb value 0) eqn:Hkeep.
  - injection Hrun as <- <- <-. reflexivity.
  - apply Z.eqb_neq in Hkeep.
    assert (Hdistinct : elem <> root) by (intros ->; congruence).
    rewrite (IH _ _ Hrun). now apply stock_heap_pop_keeps_other_members.
Qed.

Section EVSIDSLoop.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition stock_evsids_assignment_cell value : Rep :=
    primR Tschar 1$m (Vint value).

  Lemma stock_evsids_assignment_at (values : ptr) assignments index value :
    assignments !! index = Some value ->
    let Cell := (values .[ Tschar ! Z.of_nat index ] |-> stock_evsids_assignment_cell value)%I in
    values |-> arrayR Tschar stock_evsids_assignment_cell assignments |--
    Cell ** (Cell -* values |-> arrayR Tschar stock_evsids_assignment_cell assignments).
  Proof.
    intros Hlookup Cell.
    assert (Hlen : length (take index assignments) = index).
    { rewrite firstn_length. apply Nat.min_l. eapply lookup_lt_Some in Hlookup; lia. }
    pose proof (take_drop_middle _ _ _ Hlookup) as Hsplit.
    rewrite -Hsplit arrayR_app !_at_sep !_at_offsetR Hlen arrayR_cons !_at_sep.
    iIntros "(Hprefix & Htype & Hcell & Htail)". unfold Cell. iFrame "Hcell".
    iIntros "Hcell". iFrame.
  Qed.

  Definition stock_evsids_freed (array : ptr) live initial : mpred :=
    ([∗ list] i ∈ seq live (initial - live), array .[ Tuint ! Z.of_nat i ] |-> tblockR Tuint 1$m)%I.

  Local Lemma stock_evsids_freed_step (array : ptr) live initial :
    (S live <= initial)%nat ->
    stock_evsids_freed array (S live) initial **
    (array .[ Tuint ! Z.of_nat live ] |-> tblockR Tuint 1$m)
    |-- stock_evsids_freed array live initial.
  Proof.
    intros Hlive. unfold stock_evsids_freed.
    replace (initial - live)%nat with (S (initial - S live)) by lia.
    simpl seq. iIntros "[$ $]".
  Qed.

  Theorem wp_stock_evsids_loop ρ (this pres scores_buf array positions values : ptr)
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe qv
      (scores : list stock_score_double) (assignments items slots : list Z)
      old capacity sz fuel initial (K : Kpred) :
    _this ρ = this -> _local ρ "res" = pres -> size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat initial <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    (length items <= fuel)%nat -> (length items <= initial)%nat ->
    stock_score_inverse items slots -> stock_heap_scored_items scores items ->
    stock_evsids_covered assignments items -> stock_evsids_available assignments items ->
    let Heap := stock_scores_address this in
    let V := stock_score_array_address Heap in
    let H := stock_score_heap_tablesR Heap array positions qh qs qb 1 qps qpb qpe in
    let A := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qobj qv values)%I in
    let Bytes := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let Res z := (pres |-> primR Tint 1$m (Vint z))%I in
    let S := stock_score_stabR (stock_heap_order_address Heap) this scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    denoteModule stock_caller_tu ** stock_swap_entry ** stock_vector_pop_symbols V **
    A ** Bytes ** Res old ** H items slots ** S ** Scores ** Cap ** G **
    stock_evsids_freed array (length items) initial **
    (Forall chosen result result_slots,
      [| stock_evsids_run fuel scores assignments items slots = Some (chosen, result, result_slots) |] -*
      [| assignments !! Z.to_nat chosen = Some 0 |] -*
      [| stock_score_inverse result result_slots |] -* [| stock_heap_scored_items scores result |] -*
      [| (length result <= length items)%nat /\ length result_slots = length slots |] -*
      A -* Bytes -* Res chosen -* H result result_slots -* S -* Scores -* Cap -* G -*
      stock_evsids_freed array (length result) initial -* K Normal)
    |-- wp stock_decision_tu ρ (Sfor None None None None stock_evsids_body) K.
  Proof.
    intros Hthis Hres Hsize Hpositive Hinitial.
    revert items slots old. induction fuel as [|fuel IH]; intros items slots old
      Hslen Hcapacity Hfuel Hbound Hinv Hscored Hcovered Havail
      Heap V H A Bytes Res S Scores Cap G.
    all: destruct items as [|root rest]; [destruct Havail as (? & Hin & _); set_solver|].
    { simpl in Hfuel. lia. }
    assert (Hrootin : root ∈ root :: rest) by set_solver.
    destruct (Hcovered _ Hrootin) as (Hroot & value & Hvalue).
    assert (Hlen : Z.of_nat (length (root :: rest)) <= 4294967295) by lia.
    iIntros "(#Hcaller & #Hswap & #Hsym & HA & Hbytes & Hres & Htable & HS & Hscores & Hcap & HG & Hfreed & HQ)".
    iDestruct (stock_evsids_assignment_at with "Hbytes") as "[Hbyte Hbytes]"; [exact Hvalue|].
    iEval (rewrite Z2Nat.id; [|lia]) in "Hbyte".
    iEval (rewrite Z2Nat.id; [|lia]) in "Hbytes".
    iApply wp_for_unroll. cbn [for_unroll for_body_unroll].
    iApply (wp_stock_evsids_iteration _ this pres scores_buf array positions values
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe qv 1
      scores rest slots root value old capacity sz
      with "[$Hcaller $Hswap $Hsym $HA $Hbyte $Hres $Htable $HS $Hscores $Hcap $HG Hbytes Hfreed HQ]");
      [exact Hthis|exact Hres|exact Hsize|exact Hpositive|exact Hroot|exact Hlen|exact Hslen|
       exact Hcapacity|exact Hinv|exact Hscored|].
    cbn zeta. destruct (Z.eqb value 0) eqn:Hkeep.
    - simpl. iIntros (Hinv' Hscored' Hlength) "HA Hbyte Hres Htable HS Hscores Hcap HG _".
      iDestruct ("Hbytes" with "Hbyte") as "Hbytes".
      iApply ("HQ" $! root (root :: rest) slots with "[] [] [%] [%] [] HA Hbytes Hres Htable HS Hscores Hcap HG Hfreed");
        [iPureIntro; cbn [stock_evsids_run]; now rewrite Hvalue Hkeep|
         iPureIntro; now apply Z.eqb_eq in Hkeep as ->|
         exact Hinv'|exact Hscored'|iPureIntro; auto].
    - simpl. iIntros (Hinv' Hscored' [Hlength Hslots]) "HA Hbyte Hres Htable HS Hscores Hcap HG Hblock".
      iDestruct ("Hbytes" with "Hbyte") as "Hbytes".
      iDestruct (stock_evsids_freed_step with "[$Hfreed $Hblock]") as "Hfreed";
        [simpl in Hbound; exact Hbound|].
      iEval (rewrite -Hlength) in "Hfreed".
      apply Z.eqb_neq in Hkeep as Hnonzero.
      destruct (stock_evsids_pop_preserves_candidates scores assignments root rest slots value
        Hcovered Havail Hvalue Hnonzero)
        as [Hcovered' Havail'].
      iNext.
      iApply (IH _ _ root with "[$Hcaller $Hswap $Hsym $HA $Hbytes $Hres $Htable $HS $Hscores $Hcap $HG $Hfreed HQ]");
        [lia|exact Hcapacity|simpl in Hfuel; lia|simpl in Hbound; lia|exact Hinv'|exact Hscored'|
         exact Hcovered'|exact Havail'|].
      iIntros (chosen result result_slots Hrun Hchosen Hinverse Hcoverage [Hresult Hresult_slots]).
      iApply ("HQ" $! chosen result result_slots with "[] [%] [%] [%] []");
        [iPureIntro; cbn [stock_evsids_run]; now rewrite Hvalue Hkeep|
         exact Hchosen|exact Hinverse|exact Hcoverage|iPureIntro; simpl; split; lia].
  Qed.
End EVSIDSLoop.

Definition stock_evsids_release_log := Sdo (Sseq []) (Ecast Cint2bool (Eint 0 Tint)).

Section EVSIDSMethod.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_evsids_release_log ρ (K : Kpred) :
    K Normal |-- wp stock_decision_tu ρ stock_evsids_release_log K.
  Proof.
    iIntros "HK". unfold stock_evsids_release_log. iApply wp_do_unroll.
    unfold do_unroll. iApply wp_seq. iApply wp_block_nil.
    unfold wp_test. iApply wp_operand_cast_int2bool.
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply (ft_nop_id stock_decision_tu). iExact "HK".
  Qed.

  (** Contract for the entire release build of
      Internal::next_decision_variable_with_best_score. *)
  Theorem wp_stock_evsids_selector (this scores_buf array positions values : ptr)
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe qv
      (scores : list stock_score_double) (assignments items slots : list Z)
      capacity sz (Q : ptr -> epred) :
    size_of σ Tuint = Some sz -> (0 < sz)%N ->
    Z.of_nat (length items) <= 4294967295 -> Z.of_nat (length slots) <= 4294967296 ->
    0 <= capacity <= 9223372036854775807 ->
    stock_score_inverse items slots -> stock_heap_scored_items scores items ->
    stock_evsids_covered assignments items -> stock_evsids_available assignments items ->
    let Heap := stock_scores_address this in
    let V := stock_score_array_address Heap in
    let H := stock_score_heap_tablesR Heap array positions qh qs qb 1 qps qpb qpe in
    let A := (this |-> indexed_bufferR stock_internal_class Tschar "vals" qobj qv values)%I in
    let Bytes := (values |-> arrayR Tschar stock_evsids_assignment_cell assignments)%I in
    let S := stock_score_stabR (stock_heap_order_address Heap) this scores_buf qo qi qstab qbegin qptr in
    let Scores := (scores_buf |-> arrayR Tdouble stock_score_double_cell scores)%I in
    let Cap := stock_vector_capacity_endR V (array .[ Tuint ! capacity ]) qc qe in
    let G := (_global stock_heap_invalid_name |-> primR Tuint 1$c (Vint 4294967295))%I in
    denoteModule stock_caller_tu ** stock_swap_entry ** stock_vector_pop_symbols V **
    A ** Bytes ** H items slots ** S ** Scores ** Cap ** G **
    (Forall (rp : ptr) chosen result result_slots,
      [| stock_evsids_run (length items) scores assignments items slots =
        Some (chosen, result, result_slots) |] -*
      [| assignments !! Z.to_nat chosen = Some 0 |] -*
      [| stock_score_inverse result result_slots |] -* [| stock_heap_scored_items scores result |] -*
      [| (length result <= length items)%nat /\ length result_slots = length slots |] -*
      A -* Bytes -* H result result_slots -* S -* Scores -* Cap -* G -*
      stock_evsids_freed array (length result) (length items) -*
      rp |-> primR Tint 1$m (Vint chosen) -* Q rp)
    |-- wp_method stock_decision_tu stock_score_selector_ast [this] Q.
  Proof.
    intros Hsize Hpositive Hlen Hslots Hcapacity Hinv Hscored Hcovered Havail Heap V H A Bytes S Scores Cap G.
    set (Post := (Forall (rp : ptr) chosen result result_slots,
      [| stock_evsids_run (length items) scores assignments items slots =
        Some (chosen, result, result_slots) |] -*
      [| assignments !! Z.to_nat chosen = Some 0 |] -*
      [| stock_score_inverse result result_slots |] -* [| stock_heap_scored_items scores result |] -*
      [| (length result <= length items)%nat /\ length result_slots = length slots |] -*
      A -* Bytes -* H result result_slots -* S -* Scores -* Cap -* G -*
      stock_evsids_freed array (length result) (length items) -*
      rp |-> primR Tint 1$m (Vint chosen) -* Q rp)%I).
    set (P := (denoteModule stock_caller_tu ** stock_swap_entry ** stock_vector_pop_symbols V **
      A ** Bytes ** H items slots ** S ** Scores ** Cap ** G ** Post)%I).
    change (P |-- wp_method stock_decision_tu stock_score_selector_ast [this] Q). iIntros "HP".
    iApply wp_method_intro. unfold stock_score_selector_ast. cbn. iNext. iApply wp_seq.
    fold stock_evsids_body stock_evsids_release_log.
    iApply (wp_block_frame with "[] [HP]").
    { iIntros (rt). iApply Kmeth_to_Kcleanup. }
    iApply (wp_block_decl_int stock_decision_tu _ "res" (Eint 0 Tint) _ _ P);
      [reflexivity| |iExact "HP"].
    intros pres K_op. iIntros "(HP & Hnext)".
    iApply (wp_op_int _ _ 0); [exact int_bound_0|].
    iApply ("Hnext" $! 0 FreeTemps.id with "[] [HP]");
      [iPureIntro; apply ft_nop_id|].
    iIntros "Hres". unfold P. iDestruct "HP" as "(#Hcaller & #Hswap & #Hsym & HA & Hbytes & Htable & HS & Hscores & Hcap & HG & HQ)".
    rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply (wp_stock_evsids_loop _ this pres scores_buf array positions values
      qobj qh qo qi qstab qbegin qptr qs qb qc qe qps qpb qpe qv scores assignments items slots
      0 capacity sz (length items) (length items)
      with "[$Hcaller $Hswap $Hsym $HA $Hbytes $Hres $Htable $HS $Hscores $Hcap $HG HQ]");
      [reflexivity|reflexivity|exact Hsize|exact Hpositive|exact Hlen|exact Hslots|exact Hcapacity|
       lia|lia|exact Hinv|exact Hscored|exact Hcovered|exact Havail|].
    iSplitR; [unfold stock_evsids_freed; rewrite Nat.sub_diag; done|].
    iIntros (chosen result result_slots Hrun Hchosen Hinverse Hcoverage Hlength)
      "HA Hbytes Hres Htable HS Hscores Hcap HG Hfreed".
    simpl. rewrite wp_block_unfold. iModIntro. iNext. iModIntro.
    iApply wp_stock_evsids_release_log. simpl.
    set (AtReturn := (A ** Bytes ** pres |-> primR Tint 1$m (Vint chosen) **
      H result result_slots ** S ** Scores ** Cap ** G **
      stock_evsids_freed array (length result) (length items) ** Post)%I).
    iApply (wp_block_return_int stock_decision_tu _ _ [] _ chosen AtReturn);
      [reflexivity|reflexivity| |unfold AtReturn; iFrame].
    intros K_ret. unfold AtReturn.
    iIntros "((HA & Hbytes & Hres & Htable & HS & Hscores & Hcap & HG & Hfreed & HQ) & Hret)".
    iApply (wp_op_local_int with "[$Hres HA Hbytes Htable HS Hscores Hcap HG Hfreed HQ Hret]"); [reflexivity|].
    iIntros "Hres". iApply ("Hret" with "[] [HA Hbytes Hres Htable HS Hscores Hcap HG Hfreed HQ]");
      [iPureIntro; apply ft_nop_id|].
    iIntros (rp) "Hresult". unfold Kdel_int, KP. simpl.
    do 2 iModIntro.
    iSplitR; [done|].
    iSplitL "Hres"; [iExists chosen; iExact "Hres"|].
    iApply Kmeth_val_ret.
    iApply ("HQ" $! rp chosen result result_slots with "[%] [%] [%] [%] [%] HA Hbytes Htable HS Hscores Hcap HG Hfreed Hresult");
      assumption.
  Qed.
End EVSIDSMethod.

Definition stock_evsids_selector_name : obj_name :=
  "CaDiCaL::Internal::next_decision_variable_with_best_score()"%cpp_name.

Definition stock_decision_this := Ethis (Tptr (Tnamed stock_internal_class)).
Definition stock_decision_int_call (name : obj_name) :=
  Emember_call true
    (inl (name, Direct, Tfunction (@FunctionType type CC_C Ar_Definite Tint [])))
    stock_decision_this [].
Definition stock_evsids_selector_call := stock_decision_int_call stock_evsids_selector_name.

Lemma stock_evsids_selector_call_in_dispatch :
  match stock_decision_tu.(symbols) !! "CaDiCaL::Internal::next_decision_variable()"%cpp_name with
  | Some (Omethod method) =>
    match method.(m_body) with
    | Some (UserDefined (Sseq [_; _; Sif _ _ _ (Sreturn (Some call)) _])) => Some call
    | _ => None
    end
  | _ => None
  end = Some stock_evsids_selector_call.
Proof. vm_compute. reflexivity. Qed.

Section EVSIDSCall.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma wp_stock_decision_int_call ρ (this : ptr) q name method
      (K : val -> FreeTemps.t -> mpred) :
    _this ρ = this ->
    stock_decision_tu.(symbols) !! name = Some (Omethod method) ->
    type_of_value (Omethod method) =
      Tmember_func (Tnamed stock_internal_class)
        (normalize_type (Tfunction (@FunctionType type CC_C Ar_Definite Tint []))) ->
    is_Some method.(m_body) ->
    let I := (this |-> structR stock_internal_class q$m)%I in
    denoteModule stock_decision_tu ** I **
    (I -* wp_method stock_decision_tu method [this]
      (fun rp => Exists chosen : Z, rp |-> primR Tint 1$m (Vint chosen) **
        (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* K (Vint chosen) ft)))%I
    |-- wp_operand stock_decision_tu ρ (stock_decision_int_call name) K.
  Proof.
    intros Hthis Hsym Hty Hbody I. iIntros "(#Hmod & HI & HK)".
    unfold stock_decision_int_call. iApply wp_operand_member_call; [reflexivity|].
    unfold wp_mcall.
    assert (Hver : language_version stock_decision_tu = lang_version.Cpp17) by reflexivity.
    rewrite Hver. iIntros "_". unfold wp_args. cbn. unfold WPE.Mseq. cbn [read_arrow].
    unfold stock_decision_this.
    iApply (wp_this_read_arrow stock_decision_tu ρ stock_internal_class this q false
      with "[$HI HK]"); [exact Hthis|].
    iIntros "HI". unfold dispatch. iNext.
    iApply (denoteModule_wp_mfptr stock_decision_tu name method
      stock_internal_class Tint [] [this] with "[$Hmod HI HK]");
      [exact Hsym|exact Hty|exact Hbody|].
    iApply (wp_method_frame with "[] [HI HK]"); [reflexivity| |iApply ("HK" with "HI")].
    iIntros (rp) "(%chosen & Hresult & HK)".
    iApply interp_intro_id. rewrite operand_receive.unlock.
    iExists (Vint chosen). iEval (rewrite -tptsto_fuzzyR_Vxxx_primR //) in "Hresult".
    iFrame "Hresult". iApply "HK".
    iPureIntro. apply ft_nop_seq; apply ft_nop_id.
  Qed.
  Lemma wp_stock_evsids_selector_call ρ (this : ptr) q (K : val -> FreeTemps.t -> mpred) :
    _this ρ = this ->
    let I := (this |-> structR stock_internal_class q$m)%I in
    denoteModule stock_decision_tu ** I **
    (I -* wp_method stock_decision_tu stock_score_selector_ast [this]
      (fun rp => Exists chosen : Z, rp |-> primR Tint 1$m (Vint chosen) **
        (Forall ft : FreeTemps.t, [| ft_nop stock_decision_tu ft |] -* K (Vint chosen) ft)))%I
    |-- wp_operand stock_decision_tu ρ stock_evsids_selector_call K.
  Proof.
    intros Hthis. apply (wp_stock_decision_int_call _ _ _ _ stock_score_selector_ast);
      [exact Hthis|exact stock_score_selector_in_tu|reflexivity|eexists; reflexivity].
  Qed.
End EVSIDSCall.
