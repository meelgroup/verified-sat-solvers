(*
 * Layer 3: Concrete CaDiCaL Clause Representation Instance and BRiCk Proofs
 *
 * Instantiates Layer 1 [ClauseRep] for the refactored [CaDiCaL::Clause] struct
 * (explicit 32-bit [flags] word + typed [int *literals] array) and proves the
 * full BRiCk separation-logic weakest precondition for [CaDiCaL::Clause::collect() const]
 * directly against [cadical_core_cpp.source] using [ClauseModel.bitmask_collect_spec].
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
From CaDiCaLVerif.spec Require Import SatModel BitLayout ClauseModel.
From CaDiCaLVerif.iface Require Import CoreIfaces.
From CaDiCaLVerif.ast Require Import cadical_core_cpp.
From CaDiCaLVerif.cadical Require Import VarWatchProof.

Open Scope Z_scope.

Section CaDiCaLClause.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  Definition clause_cls : globname := "CaDiCaL::Clause"%cpp_name.

  Definition clause_garbage_bit_name : obj_name :=
    "CaDiCaL::Clause::GARBAGE_BIT"%cpp_name.
  Definition clause_reason_bit_name : obj_name :=
    "CaDiCaL::Clause::REASON_BIT"%cpp_name.
  Definition clause_collect_name : obj_name :=
    "CaDiCaL::Clause::collect() const"%cpp_name.

  (** Concrete BRiCk representation predicate for [CaDiCaL::Clause]:
      owns all 6 fields plus the typed literal array [lits_p |-> arrayR Tint ...]. *)
  Definition cadical_clauseR (q : Qp) (c : ClauseModel.ClauseState) : Rep :=
    Exists (w : Z) (lits_p : ptr),
      _field (Field clause_cls (field_name.Id "id"))       |-> primR Tlonglong q$m (Vint c.(ClauseModel.cl_id)) **
      _field (Field clause_cls (field_name.Id "flags"))    |-> primR Tuint q$m (Vint w) **
      _field (Field clause_cls (field_name.Id "glue"))     |-> primR Tint q$m (Vint c.(ClauseModel.cl_glue)) **
      _field (Field clause_cls (field_name.Id "size"))     |-> primR Tint q$m (Vint c.(ClauseModel.cl_size)) **
      _field (Field clause_cls (field_name.Id "pos"))      |-> primR Tint q$m (Vint c.(ClauseModel.cl_pos)) **
      _field (Field clause_cls (field_name.Id "literals")) |-> primR (Tptr Tint) q$m (Vptr lits_p) **
      as_Rep (fun _ => lits_p |-> arrayR Tint (fun l => primR Tint q$m (Vint l)) c.(ClauseModel.cl_lits)) **
      structR clause_cls q$m **
      [| ClauseModel.decode_clause_flags w
           c.(ClauseModel.cl_id) c.(ClauseModel.cl_glue)
           c.(ClauseModel.cl_size) c.(ClauseModel.cl_pos)
           c.(ClauseModel.cl_lits) = c /\
         ClauseModel.clause_wf c |].

  Lemma cadical_clauseR_wf (p : ptr) q c :
    p |-> cadical_clauseR q c |-- [| ClauseModel.clause_wf c |].
  Proof.
    unfold cadical_clauseR. rewrite _at_exists.
    iDestruct 1 as (w) "H".
    iEval (rewrite _at_exists) in "H".
    iDestruct "H" as (lits_p) "H".
    iEval (rewrite !_at_sep _at_only_provable) in "H".
    iDestruct "H" as "(_ & _ & _ & _ & _ & _ & _ & _ & [_ %Hwf])".
    iPureIntro. exact Hwf.
  Qed.

  Lemma cadical_clauseR_timeless (p : ptr) q c :
    Timeless (p |-> cadical_clauseR q c).
  Proof.
    unfold cadical_clauseR. rewrite _at_exists.
    apply bi.exist_timeless => w.
    rewrite _at_exists.
    apply bi.exist_timeless => lits_p.
    rewrite !_at_sep !_at_offsetR _at_as_Rep _at_only_provable. apply _.
  Qed.

  #[global] Instance cadical_clause_rep : ClauseRep := {|
    clause_ty        := clause_cls;
    clauseR          := cadical_clauseR;
    clauseR_wf       := cadical_clauseR_wf;
    clauseR_timeless := cadical_clauseR_timeless;
  |}.

  (** Exact [cpp2v] AST of [CaDiCaL::Clause::collect() const]. *)
  Definition clause_collect_ast : Method :=
    Build_Method Tbool clause_cls QC [] CC_C Ar_Definite exception_spec.MayThrow
      (Some (UserDefined (Sseq [
        Sreturn (Some (Ebinop Beq
          (Ebinop Band
            (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed clause_cls))))
                                 (field_name.Id "flags") false Tuint))
            (Ebinop Bor
              (Ecast Cl2r (Eglobal clause_reason_bit_name (Tconst Tuint)))
              (Ecast Cl2r (Eglobal clause_garbage_bit_name (Tconst Tuint))) Tuint) Tuint)
          (Ecast Cl2r (Eglobal clause_garbage_bit_name (Tconst Tuint))) Tbool))]))).

  (** Machine-checked AST identity against [cadical_core_cpp.source]. *)
  Lemma clause_collect_in_tu :
    cadical_core_cpp.source.(symbols) !! clause_collect_name = Some (Omethod clause_collect_ast).
  Proof. vm_compute. reflexivity. Qed.

  (** Concrete BRiCk separation-logic proof of [CaDiCaL::Clause::collect() const]:
      Given [this |-> clauseR q c] and read-only ownership of the two static
      constexpr flag masks [REASON_BIT = 1 << 14] and [GARBAGE_BIT = 1 << 9],
      calling [collect()] returns [Vbool (ClauseModel.clause_collect c)]
      without mutating [this]. *)
  Theorem wp_clause_collect (tu : translation_unit) (this : ptr) (q qr qg : Qp)
      (c : ClauseModel.ClauseState) (Q : ptr -> epred) :
    this |-> clauseR q c **
    _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) **
    _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) **
    (Forall p : ptr,
       this |-> clauseR q c -*
       _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) -*
       _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) -*
       p |-> primR Tbool 1$m (Vbool (ClauseModel.clause_collect c)) -*
       Q p)
    |-- wp_method tu clause_collect_ast [this] Q.
  Proof.
    iIntros "(Hc & Hr & Hg & HQ)".
    iEval (unfold clauseR, cadical_clause_rep, cadical_clauseR; rewrite _at_exists) in "Hc".
    iDestruct "Hc" as (w) "Hc".
    iEval (rewrite _at_exists) in "Hc".
    iDestruct "Hc" as (lits_p) "Hc".
    iEval (rewrite !_at_sep !_at_offsetR _at_as_Rep _at_only_provable) in "Hc".
    iDestruct "Hc" as "(Hid & Hfl & Hglue & Hsize & Hpos & Hlptr & Hlarr & Hst & [%Hdec %Hwf])".
    iDestruct (observe (has_type (Vint w) Tuint) with "Hfl") as "#Hty_w".
    rewrite has_type_has_type_prop. iDestruct "Hty_w" as %Hw.
    assert (Hrb : ClauseModel.REASON_BIT = 16384) by (vm_compute; reflexivity).
    assert (Hgb : ClauseModel.GARBAGE_BIT = 512) by (vm_compute; reflexivity).
    assert (Hrgb : Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT = 16896) by (vm_compute; reflexivity).
    assert (Hr_ty : has_type_prop (Vint ClauseModel.REASON_BIT) Tuint) by
      (rewrite Hrb -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hg_ty : has_type_prop (Vint ClauseModel.GARBAGE_BIT) Tuint) by
      (rewrite Hgb -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hrg_ty : has_type_prop (Vint (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT)) Tuint) by
      (rewrite Hrgb -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=; lia).
    assert (Hland_ty : has_type_prop (Vint (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT))) Tuint).
    { rewrite -has_int_type /bitsize.bound /bitsize.min_val /bitsize.max_val /=.
      assert (Hadd : ClauseModel.REASON_BIT + ClauseModel.GARBAGE_BIT =
                     Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT) by (vm_compute; reflexivity).
      assert (H16 : Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT) =
        (if Z.testbit w 14 then ClauseModel.REASON_BIT else 0) +
        (if Z.testbit w 9 then ClauseModel.GARBAGE_BIT else 0)).
      { apply Z.bits_inj'. intros i Hi.
        rewrite Z.land_spec.
        destruct (Z.testbit w 14) eqn:H14; destruct (Z.testbit w 9) eqn:H9.
        - rewrite Hadd Z.lor_spec.
          unfold ClauseModel.REASON_BIT, ClauseModel.GARBAGE_BIT.
          rewrite !BitLayout.testbit_shiftl_1; try lia.
          destruct (Z.eqb_spec i 14) as [->|]; [rewrite H14; reflexivity|].
          destruct (Z.eqb_spec i 9) as [->|]; [rewrite H9; reflexivity|].
          rewrite andb_false_r. reflexivity.
        - rewrite Z.add_0_r Z.lor_spec.
          unfold ClauseModel.REASON_BIT, ClauseModel.GARBAGE_BIT.
          rewrite !BitLayout.testbit_shiftl_1; try lia.
          destruct (Z.eqb_spec i 14) as [->|]; [rewrite H14; reflexivity|].
          destruct (Z.eqb_spec i 9) as [->|]; [rewrite H9; reflexivity|].
          rewrite andb_false_r. reflexivity.
        - rewrite Z.add_0_l Z.lor_spec.
          unfold ClauseModel.REASON_BIT, ClauseModel.GARBAGE_BIT.
          rewrite !BitLayout.testbit_shiftl_1; try lia.
          destruct (Z.eqb_spec i 14) as [->|]; [rewrite H14; reflexivity|].
          destruct (Z.eqb_spec i 9) as [->|]; [rewrite H9; reflexivity|].
          rewrite andb_false_r. reflexivity.
        - rewrite Z.add_0_r Z.bits_0 Z.lor_spec.
          unfold ClauseModel.REASON_BIT, ClauseModel.GARBAGE_BIT.
          rewrite !BitLayout.testbit_shiftl_1; try lia.
          destruct (Z.eqb_spec i 14) as [->|]; [rewrite H14; reflexivity|].
          destruct (Z.eqb_spec i 9) as [->|]; [rewrite H9; reflexivity|].
          rewrite andb_false_r. reflexivity. }
      rewrite H16 Hrb Hgb. destruct (Z.testbit w 14), (Z.testbit w 9); lia. }
    iApply wp_method_intro.
    unfold clause_collect_ast. cbn.
    iNext.
    iApply wp_seq.
    rewrite wp_block_unfold.
    iApply wp_return.
    cbn [get_return_type Kseq].
    iModIntro. iNext. iModIntro.
    iIntros (res).
    iApply wp_initialize_intro_val; [reflexivity|reflexivity|].
    cbn [qual_norm drop_qualifiers].
    iApply wp_operand_binop; [reflexivity|].
    cbn [drop_qualifiers type_of].
    assert (Hread_flags :
      forall (K : val -> FreeTemps.t -> mpred),
        this ,, _field (Field clause_cls (field_name.Id "flags")) |-> primR Tuint q$m (Vint w) **
        this |-> structR clause_cls q$m **
        (this ,, _field (Field clause_cls (field_name.Id "flags")) |-> primR Tuint q$m (Vint w) -*
         this |-> structR clause_cls q$m -* K (Vint w) FreeTemps.id)
        |-- wp_operand tu (Remp (Some this) None Tbool)
              (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed clause_cls))))
                                   (field_name.Id "flags") false Tuint)) K).
    { intros K. iIntros "(Hfl & Hst & HK)".
      iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_member; [reflexivity|].
      cbn [read_arrow].
      iApply wp_operand_this.
      iDestruct (observe (this |-> validR) with "Hst") as "#Hv".
      iEval (rewrite _at_validR) in "Hv".
      iSplitR; [iExact "Hv"|].
      iDestruct (structR_reference_to with "Hst") as "#Href_st".
      iSplitR; [iExact "Href_st"|].
      cbn [read_decl].
      iDestruct (observe (reference_to Tuint (this ,, _field (Field clause_cls (field_name.Id "flags")))) with "Hfl") as "#Href_fl".
      iSplitR; [iExact "Href_fl"|].
      iExists (Vint w).
      iSplit.
      - iExists (cQp.mk false q). iSplitL "Hfl"; [iExact "Hfl" | done].
      - iApply ("HK" with "Hfl Hst"). }
    assert (Hread_glob :
      forall (nm : obj_name) (qg' : Qp) (v : Z) (K : val -> FreeTemps.t -> mpred),
        _global nm |-> primR Tuint qg'$c (Vint v) **
        (_global nm |-> primR Tuint qg'$c (Vint v) -* K (Vint v) FreeTemps.id)
        |-- wp_operand tu (Remp (Some this) None Tbool)
              (Ecast Cl2r (Eglobal nm (Tconst Tuint))) K).
    { intros nm qg' v K. iIntros "[Hgl HK]".
      iApply wp_operand_cast_l2r_prim.
      iApply wp_glval_lval; [reflexivity|].
      iApply wp_lval_global.
      cbn [read_decl].
      iDestruct (observe (reference_to Tuint (_global nm)) with "Hgl") as "#Href_gl".
      iSplitR; [iExact "Href_gl"|].
      iExists (Vint v).
      iSplit.
      - iExists (cQp.mk true qg'). iSplitL "Hgl"; [iExact "Hgl" | done].
      - iApply ("HK" with "Hgl"). }
    assert (Hbor :
      forall (K : val -> FreeTemps.t -> mpred),
        _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) **
        _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) **
        (_global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) -*
         _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) -*
         K (Vint (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT))
           (FreeTemps.id >*> FreeTemps.id)%free)
        |-- wp_operand tu (Remp (Some this) None Tbool)
              (Ebinop Bor
                (Ecast Cl2r (Eglobal clause_reason_bit_name (Tconst Tuint)))
                (Ecast Cl2r (Eglobal clause_garbage_bit_name (Tconst Tuint))) Tuint) K).
    { intros K. iIntros "(Hr & Hg & HK)".
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      iSplit.
      - iApply (Hread_glob with "[$Hr Hg HK]"). iIntros "Hr".
        iApply (Hread_glob with "[$Hg Hr HK]"). iIntros "Hg".
        iExists (Vint (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT)).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_or; [apply _ | exact Hr_ty | exact Hg_ty] | done].
        + iApply ("HK" with "Hr Hg").
      - iApply (Hread_glob with "[$Hg Hr HK]"). iIntros "Hg".
        iApply (Hread_glob with "[$Hr Hg HK]"). iIntros "Hr".
        iExists (Vint (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT)).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_or; [apply _ | exact Hr_ty | exact Hg_ty] | done].
        + iApply ("HK" with "Hr Hg"). }
    assert (Hband :
      forall (K : val -> FreeTemps.t -> mpred),
        this ,, _field (Field clause_cls (field_name.Id "flags")) |-> primR Tuint q$m (Vint w) **
        this |-> structR clause_cls q$m **
        _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) **
        _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) **
        (this ,, _field (Field clause_cls (field_name.Id "flags")) |-> primR Tuint q$m (Vint w) -*
         this |-> structR clause_cls q$m -*
         _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) -*
         _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) -*
         (Forall ft : FreeTemps.t, [| @equiv FreeTemps.t _ ft FreeTemps.id |] -*
          K (Vint (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT))) ft))
        |-- wp_operand tu (Remp (Some this) None Tbool)
              (Ebinop Band
                (Ecast Cl2r (Emember true (Ethis (Tptr (Tconst (Tnamed clause_cls))))
                                     (field_name.Id "flags") false Tuint))
                (Ebinop Bor
                  (Ecast Cl2r (Eglobal clause_reason_bit_name (Tconst Tuint)))
                  (Ecast Cl2r (Eglobal clause_garbage_bit_name (Tconst Tuint))) Tuint) Tuint) K).
    { intros K. iIntros "(Hfl & Hst & Hr & Hg & HK)".
      iApply wp_operand_binop; [reflexivity|].
      cbn [drop_qualifiers type_of].
      iApply eval2_intro.
      iSplit.
      - iApply (Hread_flags with "[$Hfl $Hst Hr Hg HK]"). iIntros "Hfl Hst".
        iApply (Hbor with "[$Hr $Hg Hfl Hst HK]"). iIntros "Hr Hg".
        simpl. iExists (Vint (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT))).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_and; [apply _ | exact Hw | exact Hrg_ty] | done].
        + iApply ("HK" with "Hfl Hst Hr Hg [%]"). by rewrite !left_id.
      - iApply (Hbor with "[$Hr $Hg Hfl Hst HK]"). iIntros "Hr Hg".
        iApply (Hread_flags with "[$Hfl $Hst Hr Hg HK]"). iIntros "Hfl Hst".
        simpl. iExists (Vint (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT))).
        iSplit.
        + iSplit; [iLeft; iPureIntro; eapply eval_and; [apply _ | exact Hw | exact Hrg_ty] | done].
        + iApply ("HK" with "Hfl Hst Hr Hg [%]"). by rewrite !left_id. }
    assert (Hfin :
      forall ft, (ft ≡ FreeTemps.id) ->
        this ,, _field (Field clause_cls (field_name.Id "id"))       |-> primR Tlonglong q$m (Vint c.(ClauseModel.cl_id)) **
        this ,, _field (Field clause_cls (field_name.Id "flags"))    |-> primR Tuint q$m (Vint w) **
        this ,, _field (Field clause_cls (field_name.Id "glue"))     |-> primR Tint q$m (Vint c.(ClauseModel.cl_glue)) **
        this ,, _field (Field clause_cls (field_name.Id "size"))     |-> primR Tint q$m (Vint c.(ClauseModel.cl_size)) **
        this ,, _field (Field clause_cls (field_name.Id "pos"))      |-> primR Tint q$m (Vint c.(ClauseModel.cl_pos)) **
        this ,, _field (Field clause_cls (field_name.Id "literals")) |-> primR (Tptr Tint) q$m (Vptr lits_p) **
        lits_p |-> arrayR Tint (fun l => primR Tint q$m (Vint l)) c.(ClauseModel.cl_lits) **
        this |-> structR clause_cls q$m **
        _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) **
        _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) **
        (Forall p : ptr,
           this |-> clauseR q c -*
           _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) -*
           _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) -*
           p |-> primR Tbool 1$m (Vbool (ClauseModel.clause_collect c)) -*
           Q p)
        |-- Exists v' : val,
            (eval_binop tu Beq Tuint Tuint Tbool
              (Vint (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT)))
              (Vint ClauseModel.GARBAGE_BIT) v' ** True) //\\
            (res |-> tptsto_fuzzyR Tbool 1$m v' -*
             interp tu ft (|> ((|={top}=> Kcleanup tu [] (Kreturn QM (fun x => |> Q x))) (ReturnVal res))))).
    { intros ft Hft. iIntros "(Hid & Hfl & Hglue & Hsize & Hpos & Hlptr & Hlarr & Hst & Hr & Hg & HQ)".
      iExists (Vbool (ClauseModel.clause_collect c)).
      iSplit.
      - iSplit; [|done]. iLeft. iPureIntro.
        assert (Hspec :
          bool_decide (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT) = ClauseModel.GARBAGE_BIT) =
          ClauseModel.clause_collect c).
        { rewrite <- Hdec.
          rewrite <- ClauseModel.bitmask_collect_spec.
          destruct (Z.eqb_spec (Z.land w (Z.lor ClauseModel.REASON_BIT ClauseModel.GARBAGE_BIT)) ClauseModel.GARBAGE_BIT).
          - apply bool_decide_eq_true. exact e.
          - apply bool_decide_eq_false. exact n. }
        rewrite <- Hspec.
        eapply eval_eq; [apply _ | exact I | exact Hland_ty | exact Hg_ty].
      - iIntros "Hres". iEval (rewrite tptsto_fuzzyR_Vxxx_primR //) in "Hres".
        rewrite Hft !interp_unfold. iModIntro. iNext. iModIntro.
        rewrite /Kcleanup /Kat_exit /wp_make_mutables /Kreturn /Kreturn_inner /=.
        iNext. iApply ("HQ" with "[Hid Hfl Hglue Hsize Hpos Hlptr Hlarr Hst] Hr Hg Hres").
        unfold clauseR, cadical_clause_rep, cadical_clauseR.
        rewrite _at_exists. iExists w.
        rewrite _at_exists. iExists lits_p.
        rewrite !_at_sep !_at_offsetR _at_as_Rep _at_only_provable.
        iFrame. iPureIntro. split; assumption. }
    iApply eval2_intro.
    iSplit.
    - iApply (Hband with "[$Hfl $Hst $Hr $Hg Hid Hglue Hsize Hpos Hlptr Hlarr HQ]").
      iIntros "Hfl Hst Hr Hg" (ft1) "%Hft1".
      iApply (Hread_glob with "[$Hg Hid Hfl Hglue Hsize Hpos Hlptr Hlarr Hst Hr HQ]").
      iIntros "Hg".
      simpl. iApply (Hfin (FreeTemps.id >*> ft1)%free ltac:(by rewrite Hft1 left_id)
                with "[$Hid $Hfl $Hglue $Hsize $Hpos $Hlptr $Hlarr $Hst $Hr $Hg $HQ]").
    - iApply (Hread_glob with "[$Hg Hid Hfl Hglue Hsize Hpos Hlptr Hlarr Hst Hr HQ]").
      iIntros "Hg".
      iApply (Hband with "[$Hfl $Hst $Hr $Hg Hid Hglue Hsize Hpos Hlptr Hlarr HQ]").
      iIntros "Hfl Hst Hr Hg" (ft1) "%Hft1".
      simpl. iApply (Hfin (ft1 >*> FreeTemps.id)%free ltac:(by rewrite Hft1 left_id)
                with "[$Hid $Hfl $Hglue $Hsize $Hpos $Hlptr $Hlarr $Hst $Hr $Hg $HQ]").
  Qed.

End CaDiCaLClause.
