# AutoCorres2 base theory of the MiniSAT C translation unit

Status (2026-11-28): **verified end to end in PIDE and by reproducible batch
build (`MiniSat_AC2`, `isabelle/build.log`, `isabelle/audit.log`)**. The
unified translation unit covers **core solver + simplifier
(`c/minisat_simp.c`) + C API wrappers (`c/minisat_api.c`)**, checked in
Isabelle2026 + AFP AutoCorres2 (`AutoCorres2_Main`, `L4V_ARCH=ARM64`) with zero
`sorry`, `oops`, `axiomatization` or `no_body`. Top-level theorems:
`Top2.client_safe_and_sound_full` (core solver),
`Simp_Top2.simp_client_safe_and_sound_full` (simplifying solver, in
`core_global_addresses`), and the 35 C API specs in `Api_Access.thy`,
`Api_Add.thy` and `Api_Solve.thy`.

TU contents (`core_all.c.in`): `c/minisat_{types,vec,typed_vec,arena,
clause,heap,queue,assign,bcp,analyze,search,gc,maintain,input,simp,api}.c`.
Not included: `minisat_alloc.c` (trusted allocator contract),
`minisat_real.c`/`minisat_report.c` (float and reporting units, prototypes
only), `minisat_sort.c`, `minisat_occ.c`, `minisat_object_queue.c` and
`minisat_buffer.c`. The API's I/O and correspondence helpers are compiled out
by `MS_AUTOCORRES`.

Closed world for function-pointer calls (A9 of `../SIMP_PLAN.md`): the heap
comparator is `solver_var_order` or `var_elim_order` (both defined in the TU;
the simplifier comparator was renamed from `simp_elim_order` so that
AutoCorres2's name-sorted dispatch list starts with `solver_var_order`), and
the collect hook is `simp_collect_hook` (defined in the TU). Only the
interrupt hook `ms_external_interrupt_hook` remains an external prototype.

| File | Role |
|---|---|
| `core.c` | generated, gitignored: preprocessed TU given to `install_C_file` |
| `Core_Abs.thy` | `install_C_file`, prototype bodies (trusted contracts), staged `autocorres`, abstract-level prototype specs |
| `Vectors.thy` | representation predicates and `runs_to` specs of `MsIntVec` and the four typed vectors |

## Generating `core.c`

From the repository root:

```sh
sh scripts/autocorres_preprocess.sh isabelle/core/core_all.c.in isabelle/core/core.c
```

The TU source is `isabelle/core/core_all.c.in`. The command is
`clang -x c -E -P -C -nostdinc -I isabelle/c-stubs -I c -DMS_AUTOCORRES`.
`core.c` must sit next to `Core_Abs.thy`. In PIDE, load the theories by path.
Batch build: session `MiniSat_AC2` in `../ROOT` (all 136 core, simplifier and
API theories up to `core/Top2`, `core/Simp_Top2`, `core/Api_Access`,
`core/Api_Add`, `core/Api_Solve`, and `core/Simp_GCO`);
`sh scripts/check_isabelle.sh` regenerates and hash-checks `core.c`, recodes
Unicode symbols into `build/isabelle-batch`, runs
`L4V_ARCH=ARM64 isabelle build -d ../isabelle/afp/thys -d build/isabelle-batch
-v -o timeout_scale=2 -b MiniSat_AC2` (log `isabelle/build.log`) and runs the
static audit (`isabelle/audit.log`).

## Prototype bodies (`Core_Abs.thy`, trusted)

Every bodiless function of the TU has a body. Each body is defined, not
axiomatised. It overloads the `<fn>_body` constant that the C parser declared,
and is registered with `declare_prototype` after `init-autocorres`. None of
these prototypes occurs inside an expression, so `declare_prototype` creates no
read/write-confinement obligation (`done`).

| Functions | Body (`exec_spec_monad` over) | Abstracted (`<fn>'`) |
|---|---|---|
| 14 allocation wrappers `ms_realloc_T`/`ms_free_T`, T in ints, crefs, reals, watchers, watch_lists, allocations, occurrences | `realloc_spec`/`free_spec` = `L2_guarded (realloc_pre/free_pre) (L2_assume (realloc_rel/free_rel at T))` (`../alloc/Alloc_Spec.thy`), as in `Vec_Alloc.thy` | `guard; assume_result_and_state ...` (`no_heap_abs`, so callers see `exec_concrete lift_global_heap`) |
| 7 `ms_report_*` | `L2_assume (λs. {((), s)})` | `assume_result_and_state (λa. {((), a)})` |
| `ms_external_interrupt_hook` | `L2_assume (λs. {(r, t). t = s})` (any bool, state unchanged) | `assume_result_and_state (λa. {(r, t). t = a})` |
| 19 float-unit functions (`c/minisat_real.h`) | **defined by the C parser** from the trusted annotation `/** MODIFIES: */`: `Spec {(s, t). t may_not_modify_globals s}`. These cannot be overloaded, and need not be: the body is exactly "no guard, any result, globals unchanged". | `assert_result_and_state (λs. {(v, t). t = s})` |

Non-vacuity (mandatory, because an empty outcome set acts as `assume False` for
every caller):

- Outcome sets: `realloc_spec_nonempty`, `free_spec_nonempty`,
  `any_result_spec_nonempty`, `report_spec_nonempty` and
  `float_unit_spec_nonempty`.
- Abstract level: `<fn>'_nonvacuous : ¬ (<fn>' args ∙ s ⦃λ_ _. False⦄)` for
  all 19 float functions, the 7 report functions and the interrupt hook. For
  the 14 allocation wrappers it holds under `realloc_pre`/`free_pre`.
- Caller rules: `<fn>'_spec` for every float, report and interrupt-hook
  prototype.

Trusted assumptions introduced here (see `verification/TRUST.md`):

1. The libc contract for the 14 wrappers (`realloc_rel`/`free_rel`), with the
   ghost allocation table initially empty.
2. The float unit writes no program state (`MODIFIES:`). Its results are
   unconstrained, so no proof can depend on float values.
3. Reporting writes no program state.
4. A user-installed interrupt hook writes no program state; it may return any
   value.

The collect hook is no longer trusted: the former external prototype
`ms_external_collect_hook` (guard `False`) is gone. The hook call in
`ms_solver_garbage_collect` is now a verified closed world: `collect_hook` is
either NULL or `simp_collect_hook`, whose body is part of the TU. The core
theorems still assume `collect_hook = NULL` (W11); the simplifier invariant
will allow `simp_collect_hook`.

## Abstraction

The staged `autocorres` calls copy the surveys: the 22 core `scope`s of
`../survey/Core_Survey.thy` unchanged and in order, plus the 10 simplifier
stages of `../survey/Simp_Survey.thy` (occurrence vectors; `var_elim_order`
before the heap; the simplifier GC between `ms_solver_reloc_all` and
`ms_solver_garbage_collect`; then add_clause and six simplifier stages after
`ms_solver_solve`), and a final unscoped call that covers the API wrappers.
`verbose = -1`, options repeated on every call. `init-autocorres` already needs
`addressable_fields`. `no_heap_abs` applies to the 14 allocation wrappers only;
the pure prototypes are heap-abstracted without trouble.

`addressable_fields` is the survey list plus `MsWatchList_C.entries_C` and
`MsWatcher_C.reference_C`. The core takes `&lists[a].entries`,
`&watches[i].entries` and `&watchers[j].reference` inside array elements, and
AutoCorres2's field check misses these. Without the two extra fields such a
pointer is never `PTR_VALID`, because its bytes belong to a root `MsWatchList`
or `MsWatcher`. The validity guards of the callees could then never be
discharged. The simplifier adds the 13 fields that `init-autocorres` requests
(`MsSimpSolver_C.{base,frozen,eliminated,touched,n_occ,dirty_occ,occurs,
elimclauses,subsumption,elim_heap,bwdsub_tmpunit}_C`,
`MsOccurrenceVec_C.data_C`, `MsOccurrence_C.refs_C`).

Timing in AC2 (core-only TU, before the switch): `install_C_file` about 84 s,
`init-autocorres` about 52 s, and the 23 `autocorres` calls about 742 s; the
whole theory took about 15 min. The extended TU, measured on the survey:
`install_C_file` 151 s, `init-autocorres` 74 s, the 33 `autocorres` calls about
1460 s, the whole theory about 28 min, with an ML heap peak of about 13 GiB (run
no second AutoCorres chain at the same time).
The expected warnings are `unchanged_typing` and `no_throws` failures for the
allocation wrappers and their callers, and `lifting failed` for the pure, gets
and option abstraction attempts. None of them indicates vacuity.

Representative abstracted signatures:

```
ms_solver_search'         :: MsSolver_C ptr ⇒ int ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad
ms_solver_solve_limited'  :: MsSolver_C ptr ⇒ MsIntVec_C ptr ⇒ MsLbool_C ptr ⇒ (unit, 8 word, lifted_globals) spec_monad
ms_cref_vec_push'         :: MsCRefVec_C ptr ⇒ 32 word ⇒ (unit, 8 word, lifted_globals) spec_monad
ms_real_add'              :: MsReal_C ⇒ MsReal_C ⇒ (unit, MsReal_C, lifted_globals) spec_monad
```

Heap abstraction is on: there is one heap per type in `lifted_globals`, plus
`dedicated_heap_X` for structs with addressable fields. Their `heap_X` is a
derived function, and updates go through `heap_X_map`. Word abstraction is on:
`int` parameters become `int`, and unsigned values stay words. Field pointers
appear as `PTR(MsIntVec_C) &(solver→[''trail_C''])`.

## Vectors (`Vectors.thy`)

- Typing frames: with addressable fields, `PTR_VALID` of a field pointer
  (`&solver→trail`) depends on the whole root object. `typing_frame A d d'`
  requires that the typing changes only inside `A`, and that every root object
  touching a changed byte lies inside `A`. `ptr_valid_frame` and
  `read_dedicated_heap_frame` follow from it. `lframe A s t` combines it with
  the ghost table and every record heap (28 heaps, including the dedicated
  heaps). Derived heaps (`heap_MsWatcher_C`, `heap_MsWatchList_C`,
  `heap_MsWatchListVec_C`) get their own frame and update lemmas.
- Locale `vec_inst`: `rep s v xs` has data cells that are *root* objects, and
  the old block of `realloc`/`free` must consist of root cells (`old_cells`).
  That is what makes the allocator's typing change a `typing_frame`
  (`root_in_cells`). Generic lemmas: `rep_frame`, `rep_frame_fresh`,
  `rep_update`, `rep_set_cell`, `rep_truncate`, `rep_append`,
  `realloc_rel_post`, `free_rel_post`, `realloc_lifted`, `free_lifted`,
  `realloc_step`, `free_step`, `reserve_success`.
- Interpretations: `int`, `cref`, `real`, `watcher` and `wlist`. Specs are
  named `<function>'_spec`. Preservation of a disjoint vector of any of the
  five types is `<inst>.<function>'_other`.

## Hashes (sha256)

All C sources and headers of the translation unit (as reported by
`clang -M` for `core_all.c.in`), all stub headers and the preprocessing
script (regenerated 2026-11-25 for the WP0c switch to core + simplifier + API,
after the `simp_elim_order` -> `var_elim_order` rename; `core.c`,
`c/minisat_simp.c` and `c/minisat_api.c` regenerated 2026-11-26 for the
C-port adjustments A11-A13 of `isabelle/SIMP_PLAN.md`; `core.c` and
`c/minisat_simp.c` again for A14, the SR6 rcheck guard).

```text
isabelle/core/core_all.c.in      c832f5edf55ba31e183b304931828db17af61fb64d182944d7ef5b75d68ccdad
isabelle/core/core.c             29be49088d7af0aae2a0fa094aad2382cfb248582f8d04b0cfc410863fffa811
c/minisat_types.c                dfc4b61afbdbc4e1c250605787fb1f58fd3c0bb64f28ab3f59dbfc2483074281
c/minisat_vec.c                  8f4b710ba613295fcdcae0d5e3c9d7a2679c2f8c48e680ad4d988d31362971df
c/minisat_typed_vec.c            09fcf65e6d08fee106fa419cee4782183dd0f5fc59289aebf9033f2470f5078a
c/minisat_arena.c                fc99563f9ef24665db5ac98ab78a6e883cf7c4dd74c4990a6a8ee105ae25e36a
c/minisat_clause.c               c128a836392e57ca4d4f4683703f4693138a756fb81430c4ca58976005ad1ba2
c/minisat_heap.c                 c265a04810c7cf2bc18bcfa7faef2024fc38b69b599e8c5a3bb75e5c211f7b74
c/minisat_queue.c                c54ade6122a2df3b508b88ef81333a63f31dfb9b8b661ada36b6e195728fb2b4
c/minisat_assign.c               8adeef9af586c52855801c9c766ab6d05d4093edb79b22324c4abf87f1ae0954
c/minisat_bcp.c                  1645eebb67cb73912d32697c5f09680236698337029724e9f8907508dcbd5c69
c/minisat_analyze.c              2f8a355a5f434065003dadd074ebfe9dc1f5af8c612b311ee3b0ca2a876cb3b1
c/minisat_search.c               1555c8521d923ebaaa1127bc8a4e0c172255d13b0ca3c254fdd9b41f4cc380dc
c/minisat_gc.c                   b8b4616fbea52cee7a24d4be12ed4043001355eb55f51e88c5ec0968ed1b32c2
c/minisat_maintain.c             8e329d3c69138294f3d12c0886f006c1007504fe881498b98b0e4dd6cc4f7cc1
c/minisat_input.c                cbdc2ffd2592e3d08da5a0c4af0b5fa22a4b0242d852ee555b66166a55adc2bc
c/minisat_simp.c                 eed9db2adbf9486cc9531d18bc81033836affa0e9482bbb96db85b0889693ca3
c/minisat_api.c                  a7b4cc89997e16cd54b6a5e96781d1deba9d50d066c2858bddd0480da43b4b7a
c/minisat_alloc.h                3ccdf586bd677947eaaa8d44da3b21ff3295deb101a994952ca466912c2c7d4c
c/minisat_api.h                  944d23312934fc9c84bed65d68b230fe7c225a06fff99fa751088c0d3b216347
c/minisat_arena.h                4d43b91032d04cd4ab14e609f230bda276d0faa3c83596a7ea02b625f47f4ca9
c/minisat_clause.h               41a48384564da9537042c089c2815aa3ad2617a84a20de849da4c3bf79f7a2ff
c/minisat_heap.h                 163514d52be7c9a9a1b6ca60f6602b497c49ca4c6fe461af1b0aa65705f0e26e
c/minisat_internal.h             8c3fef9031a02f86e301c1e179792f21eb39903ad47e16d5c05b5d83e64574dc
c/minisat_queue.h                45c661e1c24b02a05e5a505121ff57be9f1425a6fece29ef42bfc5970396c50c
c/minisat_real.h                 bb475a5f51e70c1b71f7722efae73a795a9569bff6d690ab239c19fe70ef9519
c/minisat_report.h               c9dae0cdabfe7d6bde1fe7aad522d1c85e2fdc53ca703d9ff3bf660608a2ff6b
c/minisat_simp.h                 05a0429905a9abf427b7ab06b86ddb6826868a8200907d73aca5f96062cde202
c/minisat_solver.h               37bd65a3e3ae65c35f8a0714568dfe15ed362ea8bcf4e616e79c0d5506ea4692
c/minisat_typed_vec.h            8ad39b797ecf35455e790d78f5046eecfa3f3ddd87816afa91541f1a9e6a0bb1
c/minisat_types.h                1f1703f1b288dff1f6d7199023242b2839445bb52b3aef8af67af89e85cf98ac
c/minisat_vec.h                  93138ab59902fa66e17c67f560acda882d3109e775de67ff14481fcdf854cf8b
isabelle/c-stubs/errno.h         72ccf3e15eaa760dc70ed4369b635ea3f510668a2cdf67370d87a199add803f6
isabelle/c-stubs/limits.h        7ff866bdd2d0651184a54f612d9ea3f26bfbac019f533edbaaa938784bfe9c25
isabelle/c-stubs/math.h          850895a36892c362c4c4be3ebc839353d3adf46cf60529fe0aa1889cbe1d1b0b
isabelle/c-stubs/stdbool.h       16a22958c37865f5e0c6b73d23f1e4cf49b1be2ccb62120337150a6bb6887495
isabelle/c-stubs/stddef.h        83da4f466b4fd704478c1507d2cca4b281ad4f8a2d00183ddaef61440c705a39
isabelle/c-stubs/stdint.h        094f944f7f0bdeb6986a2ab5ce8f0aab226294b5b1da9e9e892921945d8957c0
isabelle/c-stubs/stdio.h         a2da54382668d272331e2f0ec1abd4bd4f7704bc9301943a35023a4d39251859
isabelle/c-stubs/stdlib.h        f86018e2d3dee33c5f1cd7114e9c9030e169626f589d3125ab2f1dcd246887aa
isabelle/c-stubs/string.h        a0489d7177e7a864218439e8e411800dae9518239df01d763116aca9551364c1
scripts/autocorres_preprocess.sh a0e8bc957a3ae8b39cff11ad03d4a6562961756952d84a355134b5a36e4963ee
```
(clang: Apple clang 21.0.0.)
