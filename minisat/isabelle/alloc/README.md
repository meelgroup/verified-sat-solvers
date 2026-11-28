# Allocator specifications for AutoCorres2: the integer-vector prototype

Status: **design prototype, checked**. `Alloc_Spec.thy` and `Vec_Alloc.thy`
both have PIDE status `ok` in session `AC2` (`AutoCorres2_Main`, Isabelle2026,
`L4V_ARCH=ARM64`). They contain no `sorry`, `oops` or `axiomatization`. The
only trusted additions are the two overloaded prototype bodies and the
contract relations they use (see "Trusted base").

## Files

| File | Role | AutoCorres input? |
|---|---|---|
| `ms_alloc.h` | typed allocator interface (2 prototypes) | yes (via include) |
| `ms_alloc.c` | native implementation over `realloc`/`free` | **no** (trusted to refine the spec) |
| `minisat_vec.h`, `minisat_vec.c` | copy of `c/minisat_vec.{h,c}` using the wrappers | source of `vec.c` |
| `vec.c` | preprocessed TU given to `install_C_file` | yes |
| `Alloc_Spec.thy` | program-independent allocator model and contract (trusted part) plus derived lemmas | — |
| `Vec_Alloc.thy` | prototype bodies, `autocorres`, lifted allocator lemmas, `vec_rep`, function specs | — |

`vec.c` was regenerated with:
`clang -E -P -nostdinc -I ../c-stubs -I . -DMS_AUTOCORRES minisat_vec.c > vec.c`.
This is `scripts/autocorres_preprocess.sh` with `-I isabelle/alloc` taking the
place of `-I c`. `vec.c` has to sit next to the theory.

### Differences from `c/minisat_vec.c`

The files under `c/` are unchanged.

1. `realloc(v->data, capacity * sizeof(int))` becomes
   `ms_realloc_ints(v->data, capacity)`. This is equivalent because the vector
   already bounds `capacity` by `INT_MAX - 1`, so the wrapper's overflow check
   never fires.
2. `free(v->data)` becomes `ms_free_ints(v->data)`.
3. `#include <stdlib.h>` becomes `#include "ms_alloc.h"`.
4. StrictC rejects post-increment on a heap lvalue, so
   `v->data[v->size++] = x;` is split into `v->data[v->size] = x;` and
   `v->size = v->size + 1;`. This is the same kind of hand edit as in the
   buffer pilot. Under `vec_rep`, `data` cannot alias `size`, so the split does
   not change behaviour.

## Interface and why it takes counts

```c
int *ms_realloc_ints(int *p, size_t count);  /* count elements, not bytes */
void ms_free_ints(int *p);
```

- The interface is **typed and takes counts**. The spec states the result in
  terms of `count` `int` objects. Callers therefore never reason about bytes or
  `void*`, and the multiplication overflow lives in one trusted line of
  `ms_alloc.c` (`count > SIZE_MAX / sizeof(int)` gives `NULL`).
- `count == 0` returns `NULL` and leaves `p` untouched. This avoids the
  implementation-defined `realloc(p, 0)`. The spec's `NULL` outcome covers it.
- Other element types (CRef, Watcher, ...) get their own one-line wrappers. The
  contract `realloc_rel` / `free_rel` is generic in `'a::mem_type`.

## The model

**Ghost allocator table.** `install_C_file "vec.c" [ghostty="alloc_table"]`
adds a ghost global `ghost'state_' :: addr ⇒ nat option`. It maps the base of
each live block to its size in bytes. Only the allocator specs read or write
it, and AutoCorres lifts it as `ghost'state_''`. The table is needed because
heap typing cannot recover block boundaries, and `realloc`/`free` must know
the exact extent of the block they release.

The definitions below are trusted and live in `Alloc_Spec.thy`:

```isabelle
definition mem_agree d m m' ≡ ∀a. fst (d a) ⟶ m' a = m a      (* typed bytes kept *)
definition release A d ≡ override_on d (λ_. (False, Map.empty)) A
definition fresh_block (T::'a itself) tbl d a sz ≡
   0 ∉ {a ..+ max sz 1} ∧ unat a + sz ≤ addr_card ∧ align_of TYPE('a) dvd unat a ∧
   (∀x ∈ {a ..+ sz}. ¬ fst (d x)) ∧                                   (* untyped *)
   (∀b bsz. tbl b = Some bsz ⟶ {a ..+ sz} ∩ {b ..+ bsz} = {})        (* not a live block *)
definition alloc_typing q n d ≡ fold (λi. ptr_force_type (q +⇩p int i)) [0..<n] d
definition old_size tbl p ≡ if p = NULL then 0 else the (tbl (ptr_val p))
definition realloc_pre tbl p ≡ p = NULL ∨ ptr_val p ∈ dom tbl

definition realloc_rel (p::'a ptr) n ≡ λ(h, tbl).
  {(r, h', tbl'). r = NULL ∧ hrs_htd h' = hrs_htd h ∧ tbl' = tbl ∧
                  mem_agree (hrs_htd h) (hrs_mem h) (hrs_mem h')} ∪
  {(q, h', tbl'). let osz = old_size tbl p; d0 = release {ptr_val p ..+ osz} (hrs_htd h);
                      tbl0 = (if p = NULL then tbl else tbl(ptr_val p := None));
                      sz = n * size_of TYPE('a) in
     q ≠ NULL ∧ fresh_block TYPE('a) tbl0 d0 (ptr_val q) sz ∧
     hrs_htd h' = alloc_typing q n d0 ∧ tbl' = tbl0(ptr_val q ↦ sz) ∧
     mem_agree d0 (hrs_mem h) (hrs_mem h') ∧
     (∀j < min osz sz. hrs_mem h' (ptr_val q + of_nat j) = hrs_mem h (ptr_val p + of_nat j))}

definition free_pre tbl p ≡ p = NULL ∨ ptr_val p ∈ dom tbl
definition free_rel p ≡ λ(h, tbl). {((), h', tbl'). let d0 = release {ptr_val p ..+ old_size tbl p} (hrs_htd h) in
     hrs_htd h' = d0 ∧ tbl' = (if p = NULL then tbl else tbl(ptr_val p := None)) ∧
     mem_agree d0 (hrs_mem h) (hrs_mem h')}
```

**Prototype bodies** (`Vec_Alloc.thy`). Each body is defined, not axiomatised,
by overloading the constant the C parser declared for the bodiless prototype.
It is then registered with `declare_prototype`:

```isabelle
overloading ms_realloc_ints_body ≡ ms_realloc_ints_body begin
definition "ms_realloc_ints_body ≡ exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
   (λs. (clookup 0 (locals s), clookup 1 (locals s)))
   (λ(p::32 signed word ptr, n::64 word).
      L2_guarded (λs. realloc_pre (ghost'state_' s) p)
       (L2_assume (λs. {(r, t). ∃h' tbl'. (r, h', tbl') ∈ realloc_rel p (unat n) (t_hrs_' s, ghost'state_' s) ∧
                                      t = s⦇t_hrs_' := h', ghost'state_' := tbl'⦈})))
   (λupd. locals_update (cupdate 2 upd))"
end
declare_prototype ms_realloc_ints_body_def  done
(* ms_free_ints_body: same shape with free_pre / free_rel, result (λupd s. s) *)
autocorres [no_heap_abs = ms_realloc_ints ms_free_ints] "vec.c"
```

What this means:

- A violated precondition makes the `L2_guarded` guard fail, which is a C
  `Fault` (undefined behaviour). Proving `runs_to` therefore proves that
  `realloc`/`free` are only called on `NULL` or on live blocks. That rules out
  double-free and freeing a non-heap pointer.
- **Failure** returns `NULL` and leaves the typing and the table unchanged.
  Typed bytes keep their values. Untyped bytes may change, because allocator
  metadata lives there.
- **Success** first releases the old block. It then picks `q` with `n` cells
  that are untyped *after* the release, so `q = p` and overlap with the old
  block are both allowed. The new cells must be disjoint from every other live
  block, non-null, non-wrapping and aligned. They are typed as `n` root `int`
  objects, the same way AutoCorres2 types stack allocations. The first
  `min old new` bytes are copied and the remaining bytes are arbitrary. Every
  byte that is still typed outside the old block keeps its value, so no other
  object is invalidated, aliased or modified.

## Trusted base for the allocator

1. **The libc contract.** The real `realloc`/`free`, as wrapped by
   `ms_alloc.c`, refines `realloc_rel` / `free_rel`. In particular, a block the
   real allocator returns is untyped in the model and disjoint from every live
   block in the table. This holds because every C object the program can
   access is typed in the AutoCorres2 heap: globals, `stack_byte`/stack frames
   and earlier allocations. Accesses are guarded by validity.
2. **Initial-state obligation for the entry theorem.** The ghost table must
   match the real allocator's live blocks. At the solver API that means
   `ghost'state_' s0 = Map.empty` plus any blocks the caller hands over. A
   bogus initial entry would let `free_pre` accept a pointer that libc would
   treat as undefined behaviour.
3. `ms_alloc.c` and its count-to-bytes multiplication. It is 2 functions and
   is not processed by AutoCorres.
4. Everything else is already in the route's trusted base: the C parser, the
   stub headers and preprocessing, and the compiler.

### What AutoCorres2 trusts about a prototype

From reading `AutoCorres.thy` (`declare_prototype`) and `L1Defs.thy`
(`exec_spec_monad`):

- `declare_prototype` only registers the user's definition as the CP-phase
  body. AutoCorres then proves its usual chain (L1/L2/HL/WA/TS) from that
  body, so the `ms_vec_*'_ac_corres` theorems hold for this exact Γ. Those
  theorems are collected as `vec_ac_corres`.
- A read/write-confinement proof obligation is only generated when the
  prototype occurs inside an expression. That does not happen here, so the
  command ends with `done`.
- **Pitfall: an empty outcome set is vacuous.** `exec_spec_monad` maps an
  empty outcome set to `Fault AssumeError`, and `L1corres` treats that as
  non-failure. An outcome set that is empty for some reachable state would act
  as `assume False` and make every caller's proof vacuous. `realloc_rel` always
  contains the `NULL` outcome, and `free_rel` always contains the release
  outcome. Both facts are proved as `realloc_rel_nonempty` and
  `free_rel_nonempty`.
- **Pitfall: `no_body` is not acceptable.** By default a bodiless prototype is
  treated by the C parser's dependency analysis as reading and writing
  everything. With `no_body`, AutoCorres replaced the call by a read-only
  placeholder, `gets_the (realloc' …)`, which is not an allocator model.
- AutoCorres prints warnings that it could not prove `unchanged_typing` for
  the wrappers and their callers. These are expected and correct, because
  allocation does change the heap typing. They are not errors.

## How callers see the allocator (proved)

The wrappers are `no_heap_abs`, so heap-lifted callers contain
`exec_concrete lift_global_heap (ms_realloc_ints' p n)`. The following bridge
lemmas are proved from the contract, using the actual `lift_global_heap` and
`read_dedicated_heap` definitions:

- `realloc_ints_lifted` / `realloc_ints_L_vcg` give `realloc_post p n s q t`.
  Either `q = NULL ∧ t = s` holds. Or `q ≠ NULL` and the following all hold:
  - `lframe (OB ∪ NB ∪ …) s t`;
  - the ghost table is updated;
  - `NB` is fresh, meaning each byte is in `OB` or was untyped;
  - the new block is disjoint from the other blocks in the table;
  - `OB - NB` is untyped;
  - all `n` cells are `IS_VALID(32 word)`;
  - `n*4 ≤ addr_card`;
  - the first old cells are copied.
- `free_ints_lifted` / `free_ints_L_vcg` give `free_post`: a frame on the old
  block, the table entry removed, and the old block untyped.
- `lframe A s t` means the state changed only inside `A`. Typing and the table
  are unchanged outside `A`, and every typed heap is unchanged at pointers
  whose span avoids `A`. It is built from `read_dedicated_heap_frame`. That
  lemma shows that the lifted heap value of `p` depends only on the typing and
  the *typed* bytes of `p`'s span.
- In proofs, fold the calls with `unfolding f'_def fold_alloc_L` so that
  `runs_to_vcg` uses the `_L_vcg` rules.

## Representation predicate

```isabelle
vec_blk s v ≡ {ptr_val (vdata s v) ..+ vcap s v * 4}
vec_fp  s v ≡ ptr_span v ∪ vec_blk s v
vec_rep s v xs ≡ IS_VALID(MsIntVec_C) s v ∧
   length xs = vsize s v ∧ length xs ≤ vcap s v ∧ vcap s v * 4 ≤ addr_card ∧
   (if vdata s v = NULL then vcap s v = 0
    else 0 < vcap s v ∧ ghost'state_'' s (ptr_val (vdata s v)) = Some (vcap s v * 4) ∧
         (∀i < vcap s v. IS_VALID(32 word) s (icell (vdata s v) i))) ∧
   (∀i < length xs. heap_w32 s (icell (vdata s v) i) = UCAST(32 signed → 32) (xs ! i)) ∧
   ptr_span v ∩ vec_blk s v = {}
fresh_in s F B ≡ ∀x ∈ B. x ∈ F ∨ ¬ fst (heap_typing s x)
```

`xs :: 32 signed word list`. `icell q i` is `PTR_COERCE(32 signed word → 32 word) (q +⇩p int i)`.

## Proved specifications

Each specification is a total `runs_to` statement: no guard fails, which is
the memory-safety content, and every result satisfies the postcondition.

| Lemma | Pre | Post |
|---|---|---|
| `ms_vec_init'_spec` | `IS_VALID v` | `vec_rep t v []`, `vec_blk t v = {}`, `lframe (ptr_span v)` |
| `ms_vec_get'_spec` | `vec_rep s v xs`; when in range, `out` is a valid int disjoint from `vec_fp` | in range: `1`, `*out = xs!i`, `vec_rep t v xs`, `lframe (ptr_span out)`; otherwise `0` and `t = s` |
| `ms_vec_set'_spec` | `vec_rep s v xs` | in range: `1`, `vec_rep t v (xs[i:=x])`, `lframe (vec_blk s v)`; otherwise `0` and `t = s` |
| `ms_vec_pop'_spec` | as `get` | non-empty: `1`, `*out = last xs`, `vec_rep t v (butlast xs)`, `lframe (span out ∪ span v)`; otherwise `0` and `t = s` |
| `ms_vec_shrink'_spec` | `vec_rep s v xs` | `n ≤ len`: `1`, `take`, same block, `lframe (ptr_span v)`; otherwise `0` and `t = s` |
| `ms_vec_clear'_spec` | `vec_rep s v xs` | `d = 0`: `vec_rep t v []`, same block. `d ≠ 0`: `vec_rep t v []`, `vec_blk t v = {}`, `lframe (vec_fp s v)`, old block untyped, table entry removed |
| `ms_vec_reserve'_spec` | `vec_rep s v xs` | `(1, vec_rep t v xs, mc ≤ cap, lframe (vec_fp s v ∪ vec_blk t v), fresh_in s (vec_fp s v) (vec_blk t v), mc ≤ old cap ⟶ t = s) ∨ (0, t = s)` |
| `ms_vec_push'_spec` | `vec_rep s v xs` | `(1, vec_rep t v (xs @ [x]), frame, fresh) ∨ (0, t = s)` |
| `ms_vec_grow_to'_spec` | `vec_rep s v xs` | `n ≤ len`: `1`, `t = s`. Otherwise `(1, xs @ replicate (n-len) pad, frame, fresh) ∨ (0, t = s)`. Uses loop invariant `grow_inv` |
| `ms_vec_copy'_spec` | `vec_rep s src xs`, `vec_rep s dst ys`, footprints disjoint unless `src = dst` | `src = dst`: `1`, `t = s`. Otherwise `(1, vec_rep t dst xs, vec_rep t src xs, frame on dst, fresh) ∨ (0, t = s)`. Uses loop invariant `copy_inv` |
| `ms_vec_push'_other` | `vec_rep` of `v` and `w` with disjoint footprints | after `push v`: `vec_rep t w ys`, `w`'s footprint unchanged, footprints still disjoint |

Supporting lemmas:

- **Allocator model:** `realloc_rel_nonempty`, `free_rel_nonempty`,
  `alloc_typing_root_ptr_valid`, `alloc_typing_other`, `alloc_typing_eq`.
- **Lifted bridge:** `realloc_rel_post`, `free_rel_post`,
  `read_dedicated_heap_frame`, `lift_global_heap_lframe`, `ptr_valid_root`
  (for `𝒯 = []`).
- **Frames:** `vec_rep_frame`, `vec_rep_frame_fresh`, `vec_rep_typed`.
- **Reserve:** `vec_realloc_step` (the core of `reserve`), `reserve_arith`,
  `even_round_up_ge`.

`ms_vec_move` is not specified yet. It is `clear(dst, 1)`, a struct copy and
`init(src)`, so it composes the clear and init specs.

## How to reuse this for other containers

1. Add a typed wrapper pair `ms_realloc_T` / `ms_free_T` to `ms_alloc.h` and
   `ms_alloc.c`.
2. Give it a body of the same shape, with `realloc_rel (p :: T ptr)`. The
   contract is generic in the element type.
3. Mark the wrapper `no_heap_abs`. Copy `realloc_rel_post`/`free_rel_post`,
   which are generic apart from `icell` and the lifted-heap field names.
   `lframe` must list every lifted heap field of the new program.
4. State `X_rep` with an explicit block and footprint, and copy the
   `vec_rep_frame` / `vec_rep_frame_fresh` pattern for multi-object reasoning.
5. All containers in one C program share **one** ghost table. Install the
   whole solver TU with `[ghostty="alloc_table"]`.

## Pitfalls hit

- `declare_prototype` needs `init-autocorres "file.c"` first, otherwise it
  reports "undefined program name".
- When the prototype is not used inside an expression there is no proof
  obligation, so `by read_write_confined` fails and `done` is needed instead.
- Heap lifting fails on a prototype body that calls an opaque constant. Write
  the body using `L2_guarded` / `L2_assume` directly; an `abbreviation (input)`
  is fine. The wrappers must also be `no_heap_abs`.
- `runs_to_vcg` dropped a `data = NULL` branch hypothesis because of its
  unsafe hyp-subst, which produced an unprovable goal. Use
  `runs_to_vcg (no_unsafe_hyp_subst)` together with the split
  `realloc_ints_L_vcg` rule, which has separate NULL and non-NULL premises.
- `?d0` is the same schematic as `?d`, so do not use digit-suffixed `let`
  names. `typ` and `O` are reserved names.
- Do not add `uint w = int (unat w)` as a simp rule, because it loops with
  `int_unat`. AutoCorres writes indices as `p +⇩p uint i`; let simp normalise
  `int (unat i)` to `uint i`.
- PIDE MCP `edit` tools recode files to Unicode on disk. Run
  `isabelle symbols <file>` to restore ASCII.

## Hashes (sha256)

```text
c/minisat_vec.c (unchanged original)     6d7b5b8bba53f5eb7b9017a59d6c57f6fa92e706ca31c9bded95e823c4ca0843
c/minisat_vec.h (unchanged original)     93138ab59902fa66e17c67f560acda882d3109e775de67ff14481fcdf854cf8b
isabelle/alloc/minisat_vec.c             f0eb2b1e2ef048037506750dcb207178728025a1b179dce00ad3fc7edbd59438
isabelle/alloc/minisat_vec.h             b84091dd88eebd868fc3e86eab0cf4d18aeffb2a9a43aa15bda060a186d1e867
isabelle/alloc/ms_alloc.h                668dccfab2c611e7f259a624c9da7490d13e5f8d7439a1e15bc99ba2d54f45cb
isabelle/alloc/ms_alloc.c                e9f0eb025111c80c301f18d75d1cb97677616d0be248a0218896a3d59117b7ea
isabelle/alloc/vec.c                     36be0905a26b6032a804623fb90f0499a70ba97504173b2679e680c5d6f61fb4
```
