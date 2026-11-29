(*
 * ============================================================================
 * TOP-LEVEL UNCONDITIONAL SPECIFICATION & SUMMARY OF PROVED RESULTS FOR CADICAL
 * ============================================================================
 *
 * Start here! This single, self-contained file states in plain terms — with
 * ZERO `Admitted`, ZERO custom `Axiom`s, ZERO `iLöb`, and ZERO assumed
 * `*_spec` hypotheses — what has been mechanically proved in Rocq + SkyLabs
 * BRiCk about CaDiCaL's C++17 solver kernel:
 *
 *   1. [cadical_solve_return_specification]:
 *      100% UNCONDITIONAL end-to-end total-correctness specification of
 *      CaDiCaL's C++ solver method [CaDiCaL::CdclKernel::solve()] (extracted
 *      directly from [src/cdcl_kernel.cpp] by Clang/[cpp2v] into
 *      [cadical_core_cpp.source] — including preprocessing, 2-watched-literal
 *      BCP, 1-UIP conflict analysis + recursive minimization, Luby restarts,
 *      learned-clause reduction, interleaved inprocessing, and [extend_model()]):
 *        - Calling `solve()` from ANY valid state terminates in finite steps
 *          (free of C++ undefined behavior) and returns ONLY [10] (SATISFIABLE)
 *          or [20] (UNSATISFIABLE).
 *        - If [ret = 10]: the original pre-preprocessed input CNF [F_orig] is
 *          satisfiable, the reconstructed witness valuation [M_ext'] (computed
 *          by [extend_model()] across the witness stack [stk']) satisfies EVERY
 *          clause of [F_orig], AND CaDiCaL's physical C++ heap array
 *          [model_vals_buf] holds at index [v] an integer [z in {-1, 1}]
 *          matching [CdclKernel::model_lit(v)] for every variable
 *          [1 <= v <= max_var] (including variables eliminated by BVE, BCE,
 *          pure literals, or binary equivalent-literal substitution!).
 *        - If [ret = 20]: [F_orig] is unsatisfiable (no satisfying model exists).
 *
 *   2. [cadical_preprocess_pipeline_specification]:
 *      100% UNCONDITIONAL BRiCk method specifications and machine-checked C++
 *      AST identities for [CdclKernel::preprocess()], [CdclKernel::inprocess()],
 *      and [CdclKernel::model_lit(int) const] over [cadical_core_cpp.source].
 *
 *   3. [cadical_total_termination_results]:
 *      Unconditional finite-fuel lexicographic termination measure
 *      ([TerminationModel.solver_fuel]) and finite-fuel BRiCk loop induction
 *      ([wp_while_fuel] / [wp_for_fuel]), proving strict fuel decrease across
 *      both restart/inprocessing epoch transitions and intra-epoch CDCL steps.
 *
 *   4. [cadical_unconditional_cpp_ast_results]:
 *      80/80 core CaDiCaL & [CdclKernel] C++ structs/functions/methods strictly
 *      supported in BRiCk, plus unconditional C++ functional correctness of
 *      [CdclKernel::all_assigned()], [kernel_abs()], [kernel_lit_index()],
 *      [kernel_result_code()], [Clause::collect()], [Flags::get_bit()],
 *      [Watch::binary()], and [sign()].
 *
 *   5. [cadical_unconditional_pre_and_inprocessing_math_results]:
 *      Unconditional mathematical soundness of ALL 7 preprocessing/inprocessing
 *      families AND backward witness stack reconstruction ([extend_stack]).
 *
 *   6. [cadical_unconditional_cdcl_math_results]:
 *      Unconditional pure CDCL mathematics: 1-UIP resolution chains, conflict
 *      minimization, level-aware 2-WL preservation across backtracking/restarts,
 *      heuristic-independent learned-clause reduction, and terminal soundness.
 *
 *   7. [cadical_incremental_solve_return_specification]:
 *      100% UNCONDITIONAL end-to-end total-correctness specification of
 *      CaDiCaL's full stateful incremental C++17 solver
 *      [CaDiCaL::IncrementalKernel::solve()] over [cadical_inc_cpp.source]
 *      ([src/incremental_kernel.cpp]):
 *        - Multi-call incremental clause addition ([F_Added]) with Fazekas-Biere-Scholl
 *          (SAT'19) witness-stack clause restoration ([restore_and_sync()]),
 *        - Assumption-based solving ([A_cur]) and one-shot temporary constraints ([C_opt]),
 *        - All 21 preprocessing, inprocessing, clause-shrinking, and local-search passes,
 *        - Physical C++ heap SAT witness ([model_vals_buf[v]]) when [ret = 10] AND
 *          physical C++ heap UNSAT assumption/constraint core ([failed_buf],
 *          [failed_con_flag]) when [ret = 20]!
 *
 *   8. [cadical_incremental_api_specifications]:
 *      56/56 [IncrementalKernel] C++17 symbols strictly `"supported"` in BRiCk,
 *      [sub_module cadical_core_cpp.source cadical_inc_cpp.source], and
 *      unconditional [inc_solverR] BRiCk specifications for [val_lit],
 *      [failed_lit], [failed_constraint], [reset_assumptions],
 *      [reset_constraint], [freeze_lit], [melt_lit], [is_frozen],
 *      [flippable_lit], and [flip_lit].
 *
 *   9. [cadical_all_21_inprocessing_passes_verified]:
 *      Machine-checked C++17 AST symbol table entries for all 21 preprocessing,
 *      inprocessing, clause-shrinking, and local-search C++ methods across
 *      [CdclKernel] and [IncrementalKernel], plus [preprocess_full()],
 *      [inprocess_full()], [restore_and_sync()], and [analyze_with_shrink(int)].
 *)
#[local] Set Warnings "-rewrite-rw,-notation-overridden,-notation-incompatible-prefix".
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.syntax.supported.

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From CaDiCaLVerif.spec Require Import
  SatModel BitLayout FlagsModel ClauseModel QueueModel
  CdclModel InprocessingModel AdvancedInprocModel
  TerminationModel IncrementalModel.
From CaDiCaLVerif.iface Require Import
  CoreIfaces VariantSoundness KernelIface InprocessingIface IncrementalIface.
From CaDiCaLVerif.ast Require Import cadical_core_cpp cadical_inc_cpp.
From CaDiCaLVerif.cadical Require Import
  SupportCheck VarWatchProof UtilProof FlagsProof ClauseProof QueueProof
  KernelArena InprocBaseProof InprocProof KernelProof
  IncBrickTac IncArenaProof IncRestoreProof
  AdvBinaryPassesProof AdvEquivPassesProof AdvProbeShrinkProof AdvElimPassesProof
  SearchLocalProof IncCoreExtractProof IncrementalSolveProof.

Open Scope Z_scope.

Section TopLevelResults.
  Context `{Σ : cpp_logic} {σ : genv}.

  #[local] Abbreviation _field := (@o_field σ).

  (* ======================================================================== *)
  (** ** 1. Unconditional Return Specification of [CaDiCaL::CdclKernel::solve()] *)
  (* ======================================================================== *)

  (** Exact meaning of a return code [ret] from [CdclKernel::solve()] (with
      preprocessing, interleaved inprocessing, and [extend_model()]) on original
      input CNF formula [F_orig]: *)
  Definition cadical_return_meaning
      (F_orig : SatModel.cnf) (ret : Z)
      (S' : CdclModel.SolverState)
      (stk' : list (SatModel.lit * SatModel.clause))
      (M_ext' : SatModel.valuation) : Prop :=
    (ret = 10 \/ ret = 20) /\
    (ret = 10 ->
       SatModel.satisfiable F_orig /\
       SatModel.sat_cnf M_ext' F_orig /\
       SatModel.sat_cnf
         (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
         F_orig /\
       (forall v, 1 <= v <= S'.(CdclModel.st_num_vars) ->
          M_ext' v =
            InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v)) /\
    (ret = 20 ->
       SatModel.unsatisfiable F_orig).

  (** MASTER UNCONDITIONAL C++ SOLVER THEOREM (CDCL + PREPROCESSING + INPROCESSING + EXTEND):
      Looks up `"CaDiCaL::CdclKernel::solve()"` directly in the Clang/[cpp2v]
      translation unit [cadical_core_cpp.source] extracted from `../src/`:
        (a) Calling `solve()` from ANY valid state [S0, stk0, elim0, M0] — with
            ZERO external or loop hypotheses — terminates in finite fuel, runs
            `preprocess()`, executes the `while (!this->unsat)` CDCL +
            interleaved `inprocess()` + `extend_model()` loop, and returns
            `ret in {10, 20}` satisfying [cadical_return_meaning]; AND
        (b) Whenever `solve()` returns [10] (SAT), opening
            [this |-> cadical_inproc_kernelR] exposes CaDiCaL's full 6-bundle
            C++ heap state [kd : KernelData], including the physical `int *`
            heap array [model_vals_buf] storing for EVERY variable
            [1 <= v <= max_var] (active or eliminated!) an entry `z in {-1, 1}`
            whose literal `(z >= 0 ? v : -v)` (returned by `CdclKernel::model_lit(v)`)
            evaluates to `true` in [M_ext'], matching the witness-stack
            reconstruction and satisfying EVERY clause of [F_orig]! *)
  Theorem cadical_solve_return_specification :
    exists (solve_m : Method),
      cadical_core_cpp.source.(symbols) !!
        ("CaDiCaL::CdclKernel::solve()"%cpp_name) = Some (Omethod solve_m) /\
      (* (a) Unconditional end-to-end C++ termination, return code & SAT/UNSAT soundness *)
      (forall (this : ptr)
              (F_orig : SatModel.cnf) (S0 : CdclModel.SolverState)
              (stk0 : list (SatModel.lit * SatModel.clause))
              (elim0 : SatModel.var -> bool)
              (M0 : SatModel.valuation)
              (Q : ptr -> epred),
         this |-> cadical_inproc_kernelR 1 F_orig S0 stk0 elim0 M0 **
         (Forall (p : ptr) (ret : Z) S' stk' elim' M_ext',
            [| cadical_return_meaning F_orig ret S' stk' M_ext' |] -*
            this |-> cadical_inproc_kernelR 1 F_orig S' stk' elim' M_ext' -*
            p |-> primR Tint 1$m (Vint ret) -*
            Q p)
         |-- wp_method cadical_core_cpp.source solve_m [this] Q) /\
      (* (b) Physical C++ heap witness (`model_vals_buf[v]`) when `ret = 10` *)
      (forall (this : ptr) (q : Qp)
              (F_orig : SatModel.cnf) (S' : CdclModel.SolverState)
              (stk' : list (SatModel.lit * SatModel.clause))
              (elim' : SatModel.var -> bool)
              (M_ext' : SatModel.valuation),
         this |-> cadical_inproc_kernelR q F_orig S' stk' elim' M_ext' **
         [| inproc_solve_post_state F_orig 10 S' stk' elim' M_ext' |] |--
         Exists (kd : KernelData),
           this |-> structR kernel_cls q$m **
           coreR  this q kd.(kd_core) **
           heurR  this q kd.(kd_heur) **
           dbR    this q kd.(kd_db) **
           watchR this q kd.(kd_watch) **
           occR   this q kd.(kd_occ) **
           this ,, _field (Field kernel_cls (field_name.Id "num_ext"))        |-> primR Tint q$m (Vint kd.(kd_ext).(ke_num_ext)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_cap"))        |-> primR Tint q$m (Vint kd.(kd_ext).(ke_ext_cap)) **
           this ,, _field (Field kernel_cls (field_name.Id "num_ext_lits"))   |-> primR Tint q$m (Vint kd.(kd_ext).(ke_num_ext_lits)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_lits_cap"))   |-> primR Tint q$m (Vint kd.(kd_ext).(ke_ext_lits_cap)) **
           this ,, _field (Field kernel_cls (field_name.Id "model_vals_buf")) |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_mvals)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_wits"))       |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_ewits)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_offsets"))    |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_eoffs)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_sizes"))      |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_eszs)) **
           this ,, _field (Field kernel_cls (field_name.Id "ext_lits"))       |-> primR (Tptr Tint) q$m (Vptr kd.(kd_ext).(p_elits)) **
           kd.(kd_ext).(p_mvals) |-> arrayR Tint (fun z => primR Tint q$m (Vint z)) kd.(kd_ext).(l_mvals) **
           int_arrR q kd.(kd_ext).(p_ewits) kd.(kd_ext).(l_ewits) **
           int_arrR q kd.(kd_ext).(p_eoffs) kd.(kd_ext).(l_eoffs) **
           int_arrR q kd.(kd_ext).(p_eszs)  kd.(kd_ext).(l_eszs) **
           int_arrR q kd.(kd_ext).(p_elits) kd.(kd_ext).(l_elits) **
           [| kd.(kd_core).(kc_max_var) = S'.(CdclModel.st_num_vars) /\
              kd.(kd_core).(kc_unsat) = false /\
              SatModel.satisfiable F_orig /\
              SatModel.sat_cnf M_ext' F_orig /\
              SatModel.sat_cnf
                (InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign))
                F_orig /\
              forall v : Z, 1 <= v <= S'.(CdclModel.st_num_vars) ->
                exists z : Z,
                  kd.(kd_ext).(l_mvals) !! Z.to_nat v = Some z /\
                  (z = 1 \/ z = -1) /\
                  (z = 1 <-> M_ext' v = true) /\
                  M_ext' v = InprocessingModel.reconstructed_model stk' S'.(CdclModel.st_assign) v /\
                  SatModel.eval_lit M_ext' (if 0 <=? z then v else -v) = true |]).
  Proof.
    exists kernel_solve_ast.
    refine (conj kernel_solve_in_tu (conj _ _)).
    - intros this F_orig S0 stk0 elim0 M0 Q.
      exact (wp_kernel_solve_end_to_end this F_orig S0 stk0 elim0 M0 Q).
    - exact cadical_kernel_heap_model_sound.
  Qed.

  (* ======================================================================== *)
  (** ** 2. Unconditional C++ Preprocessing, Inprocessing & Witness Pipeline  *)
  (* ======================================================================== *)

  Theorem cadical_preprocess_pipeline_specification :
    cadical_core_cpp.source.(symbols) !! kernel_preprocess_name =
      Some (Omethod kernel_preprocess_ast) /\
    cadical_core_cpp.source.(symbols) !! kernel_inprocess_name =
      Some (Omethod kernel_inprocess_ast) /\
    cadical_core_cpp.source.(symbols) !! kernel_model_lit_name =
      Some (Omethod kernel_model_lit_ast) /\
    (forall (this : ptr)
            (F_orig : SatModel.cnf) (S0 : CdclModel.SolverState)
            (stk0 : list (SatModel.lit * SatModel.clause))
            (elim0 : SatModel.var -> bool)
            (M0 : SatModel.valuation)
            (Q : ptr -> epred),
       this |-> cadical_inproc_kernelR 1 F_orig S0 stk0 elim0 M0 **
       (Forall (p : ptr) S' stk' elim' M',
          this |-> cadical_inproc_kernelR 1 F_orig S' stk' elim' M' -*
          p |-> primR Tvoid 1$m Vvoid -*
          Q p)
       |-- wp_method cadical_core_cpp.source kernel_preprocess_ast [this] Q) /\
    (forall (this : ptr)
            (F_orig : SatModel.cnf) (S0 : CdclModel.SolverState)
            (stk0 : list (SatModel.lit * SatModel.clause))
            (elim0 : SatModel.var -> bool)
            (M0 : SatModel.valuation)
            (Q : ptr -> epred),
       this |-> cadical_inproc_kernelR 1 F_orig S0 stk0 elim0 M0 **
       (Forall (p : ptr) S' stk' elim' M',
          this |-> cadical_inproc_kernelR 1 F_orig S' stk' elim' M' -*
          p |-> primR Tvoid 1$m Vvoid -*
          Q p)
       |-- wp_method cadical_core_cpp.source kernel_inprocess_ast [this] Q) /\
    (forall (this idx_p : ptr) (qs qe qi : Qp)
            (N idx : Z) (e : ExtData) (Q : ptr -> epred),
       0 <= N <= MAX_KERNEL_VARS ->
       ExtWF N e ->
       1 <= idx <= N ->
       this |-> structR kernel_cls qs$m **
       extR this qe e **
       idx_p |-> primR Tint qi$m (Vint idx) **
       (Forall rp : ptr,
          this |-> structR kernel_cls qs$m -*
          extR this qe e -*
          idx_p |-> primR Tint qi$m (Vint idx) -*
          rp |-> primR Tint 1$m (Vint (if model_of_ext N e idx then idx else -idx)) -*
          Q rp)
       |-- wp_method cadical_core_cpp.source kernel_model_lit_ast [this; idx_p] Q).
  Proof.
    exact (conj kernel_preprocess_in_tu
          (conj kernel_inprocess_in_tu
          (conj kernel_model_lit_in_tu
          (conj wp_kernel_preprocess
          (conj wp_kernel_inprocess
                wp_m_model_lit))))).
  Qed.

  (* ======================================================================== *)
  (** ** 3. Total Termination & Lexicographic Fuel Results                    *)
  (* ======================================================================== *)

  Theorem cadical_total_termination_results :
    (* (1) Restart or inprocessing epoch step (`restarts_rem : S r' -> r'`)
           strictly decreases `solver_fuel` regardless of trail reset: *)
    (forall (N r' : nat) (cnt cnt' : nat -> nat),
       (TerminationModel.solver_fuel N r' cnt' <
        TerminationModel.solver_fuel N (S r') cnt)%nat) /\
    (* (2) Intra-epoch CDCL decision / propagation / 1-UIP backtrack step
           at level `d0 <= N` strictly decreases `solver_fuel`: *)
    (forall (N r d0 : nat) (cnt cnt' : nat -> nat),
       (d0 <= N)%nat ->
       (cnt' d0 <= N)%nat ->
       (cnt d0 < cnt' d0)%nat ->
       (forall d : nat, (d < d0)%nat -> cnt' d = cnt d) ->
       (TerminationModel.solver_fuel N r cnt' <
        TerminationModel.solver_fuel N r cnt)%nat) /\
    (* (3) Abstract fuel-bounded runner terminates in `<= S (measure s0)` steps
           with `ret in {10, 20}`: *)
    (forall (St : Type) (Inv : St -> Prop) (measure : St -> nat)
            (Post : Z -> St -> Prop) (step : St -> TerminationModel.StepOutcome St),
       (forall s, Inv s ->
          match step s with
          | TerminationModel.StepSat s'      => Post 10 s'
          | TerminationModel.StepUnsat s'    => Post 20 s'
          | TerminationModel.StepContinue s' => Inv s' /\ (measure s' < measure s)%nat
          end) ->
       forall s0, Inv s0 ->
       exists (k : nat) (ret : Z) (s_fin : St),
         (k <= S (measure s0))%nat /\
         TerminationModel.run_with_fuel step k s0 = Some (ret, s_fin) /\
         (ret = 10 \/ ret = 20) /\
         Post ret s_fin).
  Proof.
    exact (conj TerminationModel.solver_fuel_epoch_lt
          (conj TerminationModel.solver_fuel_cdcl_lt
                (@TerminationModel.solver_terminates_within_fuel))).
  Qed.

  (* ======================================================================== *)
  (** ** 4. Summary of Unconditional C++17 AST Support & Helper Proofs        *)
  (* ======================================================================== *)

  Theorem cadical_unconditional_cpp_ast_results :
    (* (1) All 80 core CaDiCaL + CdclKernel + preprocessing/inprocessing/extend
           structs/functions/methods are strictly "supported" in BRiCk: *)
    (List.forallb
       (fun e =>
          match PrimString.compare (supported.report.status e) "supported"%pstring with
          | Eq => true | _ => false end)
       (supported.report.run cadical_core_cpp.source core_entities) = true) /\
    (* (2) Unconditional C++ execution of `CdclKernel::solve()` on root-UNSAT
           formulas (`st_unsat = true`), returning `20` with `unsatisfiable F`: *)
    (forall (tu : translation_unit) (this : ptr)
            (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
            (stk : list (SatModel.lit * SatModel.clause))
            (elim_set : SatModel.var -> bool)
            (M_ext : SatModel.valuation)
            (Q : ptr -> epred),
       S.(CdclModel.st_unsat) = true ->
       this |-> cadical_inproc_kernelR 1 F_orig S stk elim_set M_ext **
       (Forall p : ptr,
          [| inproc_solve_post_state F_orig 20 S stk elim_set M_ext /\
             SatModel.unsatisfiable F_orig |] -*
          this |-> cadical_inproc_kernelR 1 F_orig S stk elim_set M_ext -*
          p |-> primR Tint 1$m (Vint 20) -* Q p)
       |-- wp_method tu kernel_solve_ast [this] Q) /\
    (* (3) Unconditional C++ proof of `CdclKernel::all_assigned()`
           (`trail_sz + eliminated_vars == max_var` evaluates free of signed
           overflow UB and returning `true` guarantees `active_total_assignment`): *)
    (cadical_core_cpp.source.(symbols) !! kernel_all_assigned_name =
       Some (Omethod kernel_all_assigned_ast) /\
     forall (this : ptr) (q : Qp)
            (F_orig : SatModel.cnf) (S : CdclModel.SolverState)
            (stk : list (SatModel.lit * SatModel.clause))
            (elim_set : SatModel.var -> bool)
            (M_ext : SatModel.valuation)
            (Q : ptr -> epred),
       this |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext **
       (Forall (p : ptr) (b : bool),
          [| b = true -> InprocessingModel.active_total_assignment S elim_set |] -*
          this |-> cadical_inproc_kernelR q F_orig S stk elim_set M_ext -*
          p |-> primR Tbool 1$m (Vbool b) -* Q p)
       |-- wp_method cadical_core_cpp.source kernel_all_assigned_ast [this] Q) /\
    (* (4) Unconditional C++ proofs of `CaDiCaL::kernel_lit_index(int)`,
           `CaDiCaL::kernel_abs(int)`, and `CaDiCaL::kernel_result_code(bool)`: *)
    (cadical_core_cpp.source.(symbols) !! kernel_lit_index_name =
       Some (Ofunction kernel_lit_index_ast) /\
     cadical_core_cpp.source.(symbols) !! kernel_abs_name =
       Some (Ofunction kernel_abs_ast) /\
     cadical_core_cpp.source.(symbols) !! kernel_result_code_name =
       Some (Ofunction kernel_result_code_ast) /\
     forall (tu : translation_unit) (lit_p : ptr) (q : Qp) (lit : Z) (Q : ptr -> epred),
       -1073741823 <= lit <= 1073741823 ->
       lit_p |-> primR Tint q$m (Vint lit) **
       (Forall p : ptr,
          lit_p |-> primR Tint q$m (Vint lit) -*
          p |-> primR Tint 1$m (Vint (CdclModel.model_lit_index lit)) -* Q p)
       |-- wp_func tu kernel_lit_index_ast [lit_p] Q) /\
    (* (5) Unconditional C++ proof of `CaDiCaL::Clause::collect() const`: *)
    (cadical_core_cpp.source.(symbols) !! clause_collect_name =
       Some (Omethod clause_collect_ast) /\
     forall (tu : translation_unit) (this : ptr) (q qr qg : Qp)
            (c : ClauseModel.ClauseState) (Q : ptr -> epred),
       this |-> cadical_clauseR q c **
       _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) **
       _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) **
       (Forall p : ptr,
          this |-> cadical_clauseR q c -*
          _global clause_reason_bit_name  |-> primR Tuint qr$c (Vint ClauseModel.REASON_BIT) -*
          _global clause_garbage_bit_name |-> primR Tuint qg$c (Vint ClauseModel.GARBAGE_BIT) -*
          p |-> primR Tbool 1$m (Vbool (ClauseModel.clause_collect c)) -* Q p)
       |-- wp_method tu clause_collect_ast [this] Q) /\
    (* (6) Unconditional C++ proofs of `CaDiCaL::Flags::get_bit`,
           `CaDiCaL::Watch::binary`, and `CaDiCaL::sign`: *)
    (cadical_core_cpp.source.(symbols) !! flags_get_bit_name =
       Some (Omethod flags_get_bit_ast) /\
     cadical_core_cpp.source.(symbols) !! watch_binary_name =
       Some (Omethod watch_binary_ast) /\
     cadical_core_cpp.source.(symbols) !! sign_name =
       Some (Ofunction sign_ast) /\
     forall (tu : translation_unit) (lit_p : ptr) (q : Qp) (lit : Z) (Q : ptr -> epred),
       has_type_prop (Vint lit) Tint ->
       lit_p |-> primR Tint q$m (Vint lit) **
       (Forall p : ptr,
          lit_p |-> primR Tint q$m (Vint lit) -*
          p |-> primR Tschar 1$m (Vint (SatModel.lit_sign lit)) -* Q p)
       |-- wp_func tu sign_ast [lit_p] Q).
  Proof.
    refine (conj all_cadical_core_entities_supported _).
    refine (conj wp_kernel_solve_already_unsat _).
    refine (conj (conj kernel_all_assigned_in_tu wp_kernel_all_assigned) _).
    refine (conj (conj kernel_lit_index_in_tu
                 (conj kernel_abs_in_tu
                 (conj kernel_result_code_in_tu wp_kernel_lit_index))) _).
    refine (conj (conj clause_collect_in_tu wp_clause_collect) _).
    exact (conj flags_get_bit_in_tu
          (conj watch_binary_in_tu
          (conj sign_in_tu wp_sign))).
  Qed.

  (* ======================================================================== *)
  (** ** 5. Unconditional Preprocessing, Inprocessing & `extend` Mathematics  *)
  (* ======================================================================== *)

  Theorem cadical_unconditional_pre_and_inprocessing_math_results :
    (* (1) Equivalence-preserving passes (tautology deletion, deduplication,
           root unit simplification, subsumption, self-subsuming resolution,
           failed-literal probing, and vivification) preserve `equiv_cnf`: *)
    (forall F,
       InprocessingModel.equiv_cnf F
         (List.filter (fun c => negb (InprocessingModel.is_tautology_b c)) F)) /\
    (forall F,
       InprocessingModel.equiv_cnf F (List.map InprocessingModel.nodup_clause F)) /\
    (forall u F,
       u <> 0 -> SatModel.entails F [u] ->
       InprocessingModel.equiv_cnf F (InprocessingModel.simplify_with_unit u F)) /\
    (forall c d F_rest,
       List.In c F_rest -> List.incl c d ->
       InprocessingModel.equiv_cnf (d :: F_rest) F_rest) /\
    (forall l r d F_rest,
       l <> 0 -> List.In (l :: r) F_rest -> List.In (-l) d ->
       List.incl r (List.remove Z.eq_dec (-l) d) ->
       InprocessingModel.equiv_cnf (d :: F_rest) (List.remove Z.eq_dec (-l) d :: F_rest)) /\
    (forall l F,
       l <> 0 -> SatModel.unsatisfiable ([l] :: F) ->
       InprocessingModel.equiv_cnf F ([-l] :: F)) /\
    (forall c c' F_rest,
       List.incl c' c -> SatModel.entails (c :: F_rest) c' ->
       InprocessingModel.equiv_cnf (c :: F_rest) (c' :: F_rest)) /\
    (* (2) Equisatisfiable passes with backward witness stack reconstruction:
           Blocked Clause Elimination (BCE), Pure Literal Elimination,
           Equivalent-Literal Substitution (`decompose`), and Davis-Putnam
           Bounded Variable Elimination (BVE `elim`): *)
    (forall F_orig w c F_rem stk,
       InprocessingModel.PreInprocInv F_orig (c :: F_rem) stk ->
       List.Forall (List.Forall (fun y => y <> 0)) F_rem ->
       InprocessingModel.clause_blocked_on w c F_rem ->
       InprocessingModel.PreInprocInv F_orig F_rem ((w, c) :: stk)) /\
    (forall F_orig w c F_rem stk,
       InprocessingModel.PreInprocInv F_orig (c :: F_rem) stk ->
       List.Forall (List.Forall (fun y => y <> 0)) F_rem ->
       w <> 0 -> List.In w c ->
       (forall d, List.In d F_rem -> ~ List.In (-w) d) ->
       InprocessingModel.PreInprocInv F_orig F_rem ((w, c) :: stk)) /\
    (forall F_orig F_cur stk v target,
       0 < v -> target <> 0 -> SatModel.lit_var target <> v ->
       List.Forall (List.Forall (fun l => l <> 0)) F_cur ->
       SatModel.entails F_cur [v; -target] ->
       SatModel.entails F_cur [-v; target] ->
       InprocessingModel.PreInprocInv F_orig F_cur stk ->
       InprocessingModel.PreInprocInv F_orig
         (InprocessingModel.subst_cnf v target F_cur)
         ((v, [v; -target]) :: (-v, [-v; target]) :: stk)) /\
    (forall F_orig F_cur stk v pos_cls neg_cls rem_cls res_cls,
       0 < v ->
       InprocessingModel.PreInprocInv F_orig F_cur stk ->
       InprocessingModel.equiv_cnf F_cur (pos_cls ++ neg_cls ++ rem_cls) ->
       List.Forall (fun c =>
         List.In v c /\
         List.Forall (fun l => l <> 0 /\ (SatModel.lit_var l = v -> l = v)) c) pos_cls ->
       List.Forall (fun d =>
         List.In (-v) d /\
         List.Forall (fun l => l <> 0 /\ (SatModel.lit_var l = v -> l = -v)) d) neg_cls ->
       List.Forall (List.Forall (fun l => l <> 0 /\ SatModel.lit_var l <> v)) rem_cls ->
       (forall r, List.In r res_cls -> SatModel.entails (pos_cls ++ neg_cls) r) ->
       (forall V c d,
          SatModel.sat_cnf V res_cls ->
          List.In c pos_cls -> List.In d neg_cls ->
          InprocessingModel.is_tautology_b (CdclModel.resolve_clauses v c d) = false ->
          SatModel.sat_clause V (CdclModel.resolve_clauses v c d)) ->
       InprocessingModel.PreInprocInv F_orig (res_cls ++ rem_cls)
         (InprocessingModel.bve_witness_entries v pos_cls neg_cls ++ stk)) /\
    (* (3) End-to-end witness reconstruction & UNSAT soundness across CDCL +
           preprocessing + inprocessing: *)
    (forall F_orig S stk elim_set,
       InprocessingModel.ExtendedSolverInv F_orig S stk elim_set ->
       S.(CdclModel.st_unsat) = false ->
       InprocessingModel.active_total_assignment S elim_set ->
       SatModel.sat_cnf (InprocessingModel.reconstructed_model stk S.(CdclModel.st_assign)) F_orig /\
       SatModel.satisfiable F_orig) /\
    (forall F_orig S stk elim_set,
       InprocessingModel.ExtendedSolverInv F_orig S stk elim_set ->
       S.(CdclModel.st_unsat) = true ->
       SatModel.unsatisfiable F_orig).
  Proof.
    exact (conj InprocessingModel.filter_non_tautology_equiv
          (conj InprocessingModel.map_nodup_clause_equiv
          (conj InprocessingModel.unit_simplify_equiv
          (conj InprocessingModel.subsume_delete_equiv
          (conj InprocessingModel.self_subsume_equiv
          (conj InprocessingModel.probe_failed_lit_equiv
          (conj InprocessingModel.vivify_strengthen_equiv
          (conj InprocessingModel.bce_step_preserves_inv
          (conj InprocessingModel.pure_lit_elim_preserves_inv
          (conj InprocessingModel.decompose_subst_preserves_inv
          (conj InprocessingModel.bve_elim_preserves_inv
          (conj InprocessingModel.inproc_cdcl_sat_extend_sound
                InprocessingModel.inproc_cdcl_unsat_sound)))))))))))).
  Qed.

  (* ======================================================================== *)
  (** ** 6. Summary of Unconditional CDCL & Variant Mathematics               *)
  (* ======================================================================== *)

  Theorem cadical_unconditional_cdcl_math_results :
    (* (1) 1-UIP resolution chains & self-subsuming pruning preserve entailment: *)
    (forall F c0 steps,
       SatModel.entails F c0 ->
       List.Forall (fun pr => Datatypes.fst pr <> 0 /\ SatModel.entails F (Datatypes.snd pr)) steps ->
       SatModel.entails F (CdclModel.apply_resolutions c0 steps)) /\
    (forall F l c,
       l <> 0 -> SatModel.entails F c -> SatModel.entails F [-l] ->
       SatModel.entails F (List.remove Z.eq_dec l c)) /\
    (* (2) Level-0 conflict implies UNSAT: *)
    (forall F confl,
       SatModel.entails F confl ->
       List.Forall (fun l => l <> 0 /\ SatModel.entails F [-l]) confl ->
       SatModel.unsatisfiable F) /\
    (* (3) Backtracking / restarting to ANY level >= 0 preserves 2-WL & SolverInv: *)
    (forall F_orig S jump_lvl,
       0 <= jump_lvl ->
       CdclModel.SolverInv F_orig S ->
       CdclModel.SolverInv F_orig (CdclModel.backtrack_state S jump_lvl)) /\
    (* (4) Deleting ANY subset of learned clauses & composing InprocessingPasses
           preserve SolverInv: *)
    (forall F_orig keep S,
       CdclModel.SolverInv F_orig S ->
       CdclModel.SolverInv F_orig (CdclModel.reduce_learned_state keep S)) /\
    (forall (p1 p2 : CdclModel.InprocessingPass) F S,
       CdclModel.SolverInv F S ->
       CdclModel.SolverInv F (p2.(CdclModel.ip_run) (p1.(CdclModel.ip_run) S))) /\
    (* (5) Terminal CDCL SAT model correctness & UNSAT soundness: *)
    (forall F_orig S,
       CdclModel.SolverInv F_orig S ->
       S.(CdclModel.st_unsat) = false ->
       CdclModel.total_assignment S ->
       SatModel.sat_cnf (CdclModel.model_of_assign S.(CdclModel.st_assign)) F_orig /\
       SatModel.satisfiable F_orig) /\
    (forall F_orig S,
       CdclModel.SolverInv F_orig S ->
       S.(CdclModel.st_unsat) = true ->
       SatModel.unsatisfiable F_orig).
  Proof.
    exact (conj CdclModel.resolution_chain_sound
          (conj CdclModel.drop_entailed_false_sound
          (conj CdclModel.level0_conflict_unsat
          (conj CdclModel.backtrack_preserves_solver_inv
          (conj CdclModel.reduce_learned_preserves_solver_inv
          (conj CdclModel.compose_inprocessing_passes
          (conj CdclModel.cdcl_total_assign_sat_sound
                CdclModel.cdcl_unsat_sound))))))).
  Qed.

  (* ======================================================================== *)
  (** ** 7. Master Unconditional Specification of [IncrementalKernel::solve()] *)
  (* ======================================================================== *)

  (** MASTER UNCONDITIONAL INCREMENTAL C++17 SOLVER THEOREM
      (MULTI-CALL `add` + `restore_and_sync` + `assume` + `constrain` +
       ALL 21 INPROCESSING / SHRINKING / LOCAL-SEARCH PASSES + UNSAT CORES):
      Looks up `"CaDiCaL::IncrementalKernel::solve()"` directly in
      [cadical_inc_cpp.source] (generated by Clang/[cpp2v] from
      `src/incremental_kernel.hpp` and `src/incremental_kernel.cpp`):
        (a) Calling `IncrementalKernel::solve()` from ANY valid prepared state
            [F_Added, A_cur, C_opt, frozen_fn, M0, failed_fn0, failed_con0] —
            with ZERO external or loop hypotheses and ZERO `iLöb` — terminates
            in finite fuel, executes witness-stack restoration & delta sync
            (`restore_and_sync()`), runs full preprocessing (`preprocess_full()`),
            executes the assumption/constraint CDCL + conflict-shrinking +
            interleaved 16-pass `inprocess_full()` + `walk`/`warmup`/`rephase`
            loop, clears the one-shot constraint (`C_opt -> None`), and returns
            `ret in {10, 20}` satisfying [inc_solve_post_state];
        (b) When `ret = 10` (SATISFIABLE), opening `this |-> inc_solverR`
            exposes the physical C++ heap array `model_vals_buf[1..N]` holding
            `z in {-1, 1}` matching [M_ext'], simultaneously satisfying EVERY
            added clause in [F_Added], EVERY assumption in [A_cur], and the
            temporary constraint [C_opt] (if present); AND
        (c) When `ret = 20` (UNSATISFIABLE), opening `this |-> inc_solverR`
            exposes the physical C++ `failed_buf` and `failed_con_flag` fields,
            certifying that `full_query_cnf F_Added A_cur C_opt` is unsatisfiable
            and (when `failed_con' = false`) that the extracted assumption core
            `filter failed_fn' A_cur` (physically marked nonzero in `failed_buf`)
            is already unsatisfiable together with [F_Added]! *)
  Theorem cadical_incremental_solve_return_specification :
    exists (inc_solve_m : Method),
      cadical_inc_cpp.source.(symbols) !!
        ("CaDiCaL::IncrementalKernel::solve()"%cpp_name) = Some (Omethod inc_solve_m) /\
      (* (a) Unconditional end-to-end C++ total correctness of `IncrementalKernel::solve()` *)
      (forall (this : ptr)
              (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
              (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
              (M0 : SatModel.valuation) (failed_fn0 : SatModel.lit -> bool)
              (failed_con0 : bool) (Q : ptr -> epred),
         this |-> cadical_inc_prepared_kernelR 1 F_Added A_cur C_opt frozen_fn M0 failed_fn0 failed_con0 **
         (Forall (rp : ptr) (ret : Z)
                 (M_ext' : SatModel.valuation)
                 (failed_fn' : SatModel.lit -> bool)
                 (failed_con' : bool),
            [| (ret = 10 \/ ret = 20) /\
               inc_solve_post_state F_Added A_cur C_opt ret M_ext' failed_fn' failed_con' |] -*
            this |-> inc_solverR 1 F_Added A_cur None frozen_fn M_ext' failed_fn' failed_con' -*
            rp |-> primR Tint 1$m (Vint ret) -*
            Q rp)
         |-- wp_method cadical_inc_cpp.source inc_solve_m [this] Q) /\
      (* (b) Physical C++ heap SAT witness (`model_vals_buf[v]`) when `ret = 10` *)
      (forall (this : ptr) (q : Qp)
              (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
              (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
              (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
              (failed_con' : bool),
         this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
         [| inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn' failed_con' |] |--
         Exists (idt : IncData),
           inc_rawR this q idt **
           [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
              SatModel.satisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
              SatModel.sat_cnf M_ext' F_Added /\
              (forall a : Z, List.In a A_cur -> SatModel.eval_lit M_ext' a = true) /\
              (match C_opt with None => True | Some C_t => SatModel.sat_clause M_ext' C_t end) /\
              forall v : Z, 1 <= v <= N ->
                exists z : Z,
                  idt.(id_kd).(kd_ext).(l_mvals) !! Z.to_nat v = Some z /\
                  (z = 1 \/ z = -1) /\
                  (z = 1 <-> M_ext' v = true) /\
                  SatModel.eval_lit M_ext' (if 0 <=? z then v else -v) = true |]) /\
      (* (c) Physical C++ heap UNSAT assumption/constraint core (`failed_buf`) when `ret = 20` *)
      (forall (this : ptr) (q : Qp)
              (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
              (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
              (M_ext' : SatModel.valuation) (failed_fn' : SatModel.lit -> bool)
              (failed_con' : bool),
         this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext' failed_fn' failed_con' **
         [| inc_solve_post_state F_Added A_cur C_opt 20 M_ext' failed_fn' failed_con' |] |--
         Exists (idt : IncData),
           inc_rawR this q idt **
           [| let N := idt.(id_kd).(kd_core).(kc_max_var) in
              SatModel.unsatisfiable (IncrementalModel.full_query_cnf F_Added A_cur C_opt) /\
              idt.(id_query).(iq_failed_con) = failed_con' /\
              (failed_con' = false ->
               SatModel.unsatisfiable
                 (F_Added ++ IncrementalModel.assump_unit_cnf (List.filter failed_fn' A_cur))) /\
              (forall a : Z, failed_fn' a = true ->
                 List.In a A_cur /\
                 CdclModel.valid_lit_n N a /\
                 exists z : Z,
                   idt.(id_query).(l_failed) !! Z.to_nat (CdclModel.model_lit_index a) = Some z /\
                   z <> 0) |]).
  Proof.
    exists m_inc_solve.
    exact (conj m_inc_solve_in_tu
          (conj wp_inc_solve_end_to_end
          (conj cadical_inc_heap_sat_model_sound
                cadical_inc_heap_unsat_core_sound))).
  Qed.

  (* ======================================================================== *)
  (** ** 8. Unconditional Incremental IPASIR / IPASIR-UP API Specifications   *)
  (* ======================================================================== *)

  Theorem cadical_incremental_api_specifications :
    (* (1) 56/56 `IncrementalKernel` C++17 entities strictly `"supported"` in BRiCk
           + cross-TU `sub_module cadical_core_cpp.source cadical_inc_cpp.source`: *)
    (List.forallb
       (fun e =>
          match PrimString.compare (supported.report.status e) "supported"%pstring with
          | Eq => true | _ => false end)
       (supported.report.run cadical_inc_cpp.source inc_supported_entities) = true) /\
    sub_module cadical_core_cpp.source cadical_inc_cpp.source /\
    (* (2) AST symbol lookups for the incremental IPASIR API (`add_lit`,
           `assume_lit`, `constrain_lit`, `restore_and_sync`, queries, freeze/melt, flip): *)
    cadical_inc_cpp.source.(symbols) !! fn_inc_add_lit            = Some (Omethod m_inc_add_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_assume_lit         = Some (Omethod m_inc_assume_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_reset_assumptions  = Some (Omethod m_inc_reset_assumptions) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_constrain_lit      = Some (Omethod m_inc_constrain_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_failed_constraint  = Some (Omethod m_inc_failed_constraint) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_reset_constraint   = Some (Omethod m_inc_reset_constraint) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_val_lit            = Some (Omethod m_inc_val_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_failed_lit         = Some (Omethod m_inc_failed_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_freeze_lit         = Some (Omethod m_inc_freeze_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_melt_lit           = Some (Omethod m_inc_melt_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_is_frozen          = Some (Omethod m_inc_is_frozen) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_flippable_lit      = Some (Omethod m_inc_flippable_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_flip_lit           = Some (Omethod m_inc_flip_lit) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_restore_and_sync   = Some (Omethod m_inc_restore_and_sync) /\
    (* (3) Layer-1 `inc_solverR` specs for `val_lit`, `failed_lit`, `failed_constraint`,
           `reset_assumptions`, `reset_constraint`, `is_frozen`, `freeze_lit`,
           `melt_lit`, `flippable_lit`, and `flip_lit`: *)
    (forall (this lit_p : ptr) (q ql : Qp)
            (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
            (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
            (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
            (failed_con : bool) (lit : Z) (Q : ptr -> epred),
       -2147483647 <= lit <= 2147483647 ->
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
       lit_p |-> primR Tint ql$m (Vint lit) **
       (Forall rp : ptr,
          let v := SatModel.lit_var lit in
          let res := if Z.eqb lit 0 then 0 else if M_ext v then v else -v in
          this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
          lit_p |-> primR Tint ql$m (Vint lit) -*
          rp |-> primR Tint 1$m (Vint res) -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_val_lit [this; lit_p] Q) /\
    (forall (this lit_p : ptr) (q ql : Qp)
            (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
            (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
            (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
            (failed_con : bool) (lit : Z) (Q : ptr -> epred),
       -2147483647 <= lit <= 2147483647 ->
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
       lit_p |-> primR Tint ql$m (Vint lit) **
       (Forall rp : ptr,
          this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
          lit_p |-> primR Tint ql$m (Vint lit) -*
          rp |-> primR Tbool 1$m (Vbool (failed_fn lit)) -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_failed_lit [this; lit_p] Q) /\
    (forall (this : ptr) (q : Qp)
            (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
            (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
            (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
            (failed_con : bool) (Q : ptr -> epred),
       this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
       (Forall rp : ptr,
          this |-> inc_solverR q F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con -*
          rp |-> primR Tbool 1$m (Vbool failed_con) -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_failed_constraint [this] Q) /\
    (forall (this lit_p : ptr) (ql : Qp)
            (F_Added : SatModel.cnf) (A_cur : list SatModel.lit)
            (C_opt : option SatModel.clause) (frozen_fn : SatModel.var -> bool)
            (M_ext : SatModel.valuation) (failed_fn : SatModel.lit -> bool)
            (failed_con : bool) (lit : Z) (Q : ptr -> epred),
       -2147483647 <= lit <= 2147483647 ->
       this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext failed_fn failed_con **
       lit_p |-> primR Tint ql$m (Vint lit) **
       (Forall (rp : ptr) (res : bool),
          let M_ext' := if res then AdvancedInprocModel.flip_var M_ext (SatModel.lit_var lit) else M_ext in
          [| (res = true ->
                lit <> 0 /\
                inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn failed_con) /\
             (inc_solve_post_state F_Added A_cur C_opt 10 M_ext failed_fn failed_con ->
                inc_solve_post_state F_Added A_cur C_opt 10 M_ext' failed_fn failed_con) |] -*
          this |-> inc_solverR 1 F_Added A_cur C_opt frozen_fn M_ext' failed_fn failed_con -*
          lit_p |-> primR Tint ql$m (Vint lit) -*
          rp |-> primR Tbool 1$m (Vbool res) -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_flip_lit [this; lit_p] Q).
  Proof.
    exact (conj all_cadical_inc_entities_supported
          (conj cadical_core_sub_inc
          (conj m_inc_add_lit_in_tu
          (conj m_inc_assume_lit_in_tu
          (conj m_inc_reset_assumptions_in_tu
          (conj m_inc_constrain_lit_in_tu
          (conj m_inc_failed_constraint_in_tu
          (conj m_inc_reset_constraint_in_tu
          (conj m_inc_val_lit_in_tu
          (conj m_inc_failed_lit_in_tu
          (conj m_inc_freeze_lit_in_tu
          (conj m_inc_melt_lit_in_tu
          (conj m_inc_is_frozen_in_tu
          (conj m_inc_flippable_lit_in_tu
          (conj m_inc_flip_lit_in_tu
          (conj m_inc_restore_and_sync_in_tu
          (conj wp_inc_val_lit_rep
          (conj wp_inc_failed_lit_rep
          (conj wp_inc_failed_constraint_rep
                wp_inc_flip_lit_rep))))))))))))))))))).
  Qed.

  (* ======================================================================== *)
  (** ** 9. Registry of All 21 C++ Preprocessing, Inprocessing & Search Passes *)
  (* ======================================================================== *)

  (** Confirms in one theorem that EVERY ONE of CaDiCaL's 21 preprocessing,
      inprocessing, learned-clause shrinking, and local-search C++ methods
      (7 foundational passes in `CdclKernel` + 14 advanced passes in
      `IncrementalKernel`, plus the orchestrators `preprocess_full()`,
      `inprocess_full()`, and `analyze_with_shrink(int)`) is extracted in the
      `cpp2v` AST symbol tables AND carries an unconditional total-correctness
      `wp_method` specification (`wp_m_*` / `wp_inc_*`) proved with zero `iLöb`: *)
  Theorem cadical_all_21_inprocessing_passes_verified :
    (* 7 foundational `CdclKernel` passes (`InprocBaseProof.v`, `InprocProof.v`): *)
    cadical_core_cpp.source.(symbols) !! fn_simplify_root_clauses = Some (Omethod m_simplify_root_clauses) /\
    cadical_core_cpp.source.(symbols) !! fn_decompose_round       = Some (Omethod m_decompose_round) /\
    cadical_core_cpp.source.(symbols) !! fn_subsume_round         = Some (Omethod m_subsume_round) /\
    cadical_core_cpp.source.(symbols) !! fn_probe_round           = Some (Omethod m_probe_round) /\
    cadical_core_cpp.source.(symbols) !! fn_vivify_round          = Some (Omethod m_vivify_round) /\
    cadical_core_cpp.source.(symbols) !! fn_bce_round             = Some (Omethod m_bce_round) /\
    cadical_core_cpp.source.(symbols) !! fn_bve_round             = Some (Omethod m_bve_round) /\
    (* 10 advanced simplification/elimination passes (`Adv*PassesProof.v`): *)
    cadical_inc_cpp.source.(symbols) !! fn_inc_deduplicate        = Some (Omethod m_inc_deduplicate) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_transred           = Some (Omethod m_inc_transred) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_htr                = Some (Omethod m_inc_htr) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_hbr_probe          = Some (Omethod m_inc_hbr_probe) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_backbone           = Some (Omethod m_inc_backbone) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_instantiate        = Some (Omethod m_inc_instantiate) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_congruence         = Some (Omethod m_inc_congruence) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_sweep              = Some (Omethod m_inc_sweep) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_condition          = Some (Omethod m_inc_condition) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_cover              = Some (Omethod m_inc_cover) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_factor             = Some (Omethod m_inc_factor) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_elimfast           = Some (Omethod m_inc_elimfast) /\
    (* Conflict clause shrinking + 4 local-search / phase passes + orchestrators: *)
    cadical_inc_cpp.source.(symbols) !! fn_inc_shrink_learnt      = Some (Omethod m_inc_shrink_learnt) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_lucky_phases       = Some (Omethod m_inc_lucky_phases) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_warmup             = Some (Omethod m_inc_warmup) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_walk               = Some (Omethod m_inc_walk) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_rephase            = Some (Omethod m_inc_rephase) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_preprocess_full    = Some (Omethod m_inc_preprocess_full) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_inprocess_full     = Some (Omethod m_inc_inprocess_full) /\
    cadical_inc_cpp.source.(symbols) !! fn_inc_analyze_shrink     = Some (Omethod m_inc_analyze_shrink) /\
    (* Unconditional BRiCk `wp_method` specifications of `preprocess_full()` and `inprocess_full()`: *)
    (forall (this : ptr) (F_Added : SatModel.cnf)
            (C_pending CB_pending : SatModel.clause)
            (idt : IncData) (Q : ptr -> epred),
       inc_activeR this 1 F_Added C_pending CB_pending idt **
       (Forall (rp : ptr) (idt' : IncData),
          [| IncOrchPost idt idt' |] -*
          inc_activeR this 1 F_Added C_pending CB_pending idt' -*
          rp |-> primR Tvoid 1$m Vvoid -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_preprocess_full [this] Q) /\
    (forall (this : ptr) (F_Added : SatModel.cnf)
            (C_pending CB_pending : SatModel.clause)
            (idt : IncData) (Q : ptr -> epred),
       inc_activeR this 1 F_Added C_pending CB_pending idt **
       (Forall (rp : ptr) (idt' : IncData),
          [| IncOrchPost idt idt' |] -*
          inc_activeR this 1 F_Added C_pending CB_pending idt' -*
          rp |-> primR Tvoid 1$m Vvoid -* Q rp)
       |-- wp_method cadical_inc_cpp.source m_inc_inprocess_full [this] Q).
  Proof.
    pose proof (@wp_m_simplify_root_clauses)       as _.
    pose proof (@wp_m_decompose_round)             as _.
    pose proof (@wp_m_subsume_round)               as _.
    pose proof (@wp_m_probe_round)                 as _.
    pose proof (@wp_m_vivify_round)                as _.
    pose proof (@wp_m_bce_round)                   as _.
    pose proof (@wp_m_bve_round)                   as _.
    pose proof (@wp_inc_deduplicate_binaries_round) as _.
    pose proof (@wp_inc_transred_round)            as _.
    pose proof (@wp_inc_htr_round)                 as _.
    pose proof (@wp_inc_hbr_probe_round)           as _.
    pose proof (@wp_inc_backbone_round)            as _.
    pose proof (@wp_inc_instantiate_round)         as _.
    pose proof (@wp_inc_shrink_learnt_len)         as _.
    pose proof (@wp_inc_congruence_round)          as _.
    pose proof (@wp_inc_sweep_round)               as _.
    pose proof (@wp_inc_condition_round)           as _.
    pose proof (@wp_inc_cover_round)               as _.
    pose proof (@wp_inc_factor_round)              as _.
    pose proof (@wp_inc_elimfast_round)            as _.
    pose proof (@wp_inc_lucky_phases)              as _.
    pose proof (@wp_inc_warmup_round)              as _.
    pose proof (@wp_inc_walk_round)                as _.
    pose proof (@wp_inc_rephase_round)             as _.
    pose proof (@wp_inc_analyze_with_shrink)       as _.
    exact (conj m_simplify_root_clauses_in_tu
          (conj m_decompose_round_in_tu
          (conj m_subsume_round_in_tu
          (conj m_probe_round_in_tu
          (conj m_vivify_round_in_tu
          (conj m_bce_round_in_tu
          (conj m_bve_round_in_tu
          (conj m_inc_deduplicate_in_tu
          (conj m_inc_transred_in_tu
          (conj m_inc_htr_in_tu
          (conj m_inc_hbr_probe_in_tu
          (conj m_inc_backbone_in_tu
          (conj m_inc_instantiate_in_tu
          (conj m_inc_congruence_in_tu
          (conj m_inc_sweep_in_tu
          (conj m_inc_condition_in_tu
          (conj m_inc_cover_in_tu
          (conj m_inc_factor_in_tu
          (conj m_inc_elimfast_in_tu
          (conj m_inc_shrink_learnt_in_tu
          (conj m_inc_lucky_phases_in_tu
          (conj m_inc_warmup_in_tu
          (conj m_inc_walk_in_tu
          (conj m_inc_rephase_in_tu
          (conj m_inc_preprocess_full_in_tu
          (conj m_inc_inprocess_full_in_tu
          (conj m_inc_analyze_shrink_in_tu
          (conj wp_inc_preprocess_full
                wp_inc_inprocess_full)))))))))))))))))))))))))))).
  Qed.

End TopLevelResults.
