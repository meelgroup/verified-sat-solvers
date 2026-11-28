# Contract and invariant catalogue for the MiniSAT core C port

Status: **statement layer (frozen draft)**. This file states the representation
predicates, the global invariant and one contract per C function of the core
translation unit (`isabelle/core/core_all.c.in`). Proof agents prove these
statements in Isabelle/AutoCorres2, one function at a time, against the
AutoCorres2 abstraction of exactly that TU. Nothing here is proved yet unless it
says so; `Vec_Alloc.thy` (`vec_rep` and the `ms_vec_*` specs),
`CNF.thy`/`Solver_Invariants.thy`, `Solver_State.thy` (the frozen pure
definitions of 1.8 and 2.1-2.3: `cst`, `α`, `AINV`, `W0`-`W11`,
`solver_wf`) and `Implication_Graph.thy` (all bridge lemmas of 2.4) are the
proved inputs.

Source identity: all line references are to `c/*.c` at commit `713db3c`
(branch base of this document). Read `isabelle/PLAN.md` first.

Contents

0. Conventions
1. Representation layer
2. Global invariant `solver_wf`, the abstraction `α`, and the bridge lemmas
3. Function contracts, by layer (0 containers … 6 top level)
4. Proof plan: dependency DAG, work packages, frozen definitions, risky spots
5. Findings

---------------------------------------------------------------------------

## 0. Conventions

### 0.1 Specification form

Every contract is a total AutoCorres2 `runs_to` statement about the lifted
function `f'`:

```
P s ⟹ f' args ∙ s ⦃ λr t. Q r s t ⦄
```

`runs_to` excludes every guard failure (the memory-safety content: no invalid
pointer, no out-of-bounds index, no signed overflow, no allocator precondition
violation) and requires `Q` for every outcome. Loops whose termination is not
claimed (the restart loop of `ms_solver_solve`, and the `for (;;)` of
`ms_solver_search`, whose measure in 3.6.5 is a Stage-B obligation) are proved with the partial
correctness rule of AutoCorres2 (`runs_to_partial` / the `whileLoop` invariant
rule without variant; **check the exact rule name in the pinned AFP before
relying on it**). All other loops get a measure below.

`r = Result v` is written `r = v`. Indexing a list by a literal or variable
(`wl ! x`, `ass ! lit_var l`) means indexing by its `nat` value. Functions returning `bool` with an
out-parameter return the C value (`True`/`False`) and write the out-cell.

### 0.2 Heap notation (AutoCorres2 lifted state)

| Notation | Isabelle | Meaning |
|---|---|---|
| `s⟦q⟧` | `heap_T s q` | lifted heap value at `q :: T ptr` |
| `✓s q` | `IS_VALID(T) s q` | `q` is a valid typed pointer in `s` |
| `tbl s` | `ghost'state_'' s` | ghost allocator table `addr ⇒ nat option` (Alloc_Spec.thy) |
| `p→f` | `PTR(T_f) &(p→[''f_C''])` | pointer to field `f` (`f` listed in `addressable_fields`) |
| `cell q i` | `q +⇩p int i` | `i`-th element of a C array |
| `blk[T] q n` | `{ptr_val q ..+ n * size_of TYPE(T)}` | byte range of `n` elements |
| `lframe A s t` | Vec_Alloc.thy | only bytes in `A`, typing in `A` and the table at blocks in `A` change |
| `fresh_in s F B` | Vec_Alloc.thy | every byte of `B` is in `F` or untyped in `s` |

Values: C `int` fields are read with `sint`, `size_t`/`uint32_t` with `unat`;
literals and variables in the abstract layer are `int`/`nat` as in `CNF.thy`
(`lit = 2·var + sign`, `lit_var l = nat (l div 2)`, `lit_neg l = l XOR 1`).
`UNDEF ≡ 0xFFFFFFFF :: 32 word` (`MS_CREF_UNDEF`). Lifted booleans:
`0 = true, 1 = false, 2 = undef` (3 also means undef, see `ms_lbool_equal`).

### 0.3 Shorthands used in contracts

* `WF s p Σ` ≡ `solver_rep s p Σ ∧ solver_wf Σ` (Section 2).
* `Dead t p` ≡ `∃Σ'. solver_rep t p Σ' ∧ failed Σ'` — the release-only state.
* **FAIL** (failure postcondition): `r = False ∧ Dead t p ∧ SFrame s t`. Every
  `solver_fail` path (`minisat_internal.h:27-31`) and every
  `analysis_var` failure (`minisat_analyze.c:8-15`, sets `failed`, returns -1)
  ends here. After FAIL only `ms_solver_release` may follow; no contract below
  has `Dead` in its precondition except `ms_solver_release`.
* **SFrame s t** (solver frame): `lframe (sfp s p ∪ sfp t p ∪ L) s t`, where
  `sfp` is the solver footprint (1.9) and `L` the footprint of the
  caller-supplied out cells/vectors named in the precondition; every block
  present in `tbl t` but not in `tbl s` is `fresh_in s (sfp s p ∪ L)`; table
  entries outside solver/caller blocks are unchanged.
* "Σ' = Σ except c₁, …, cₙ": the abstract record (1.8) changes only in the
  listed components (capacities and block addresses are not record components
  and may change wherever an allocation call is made).
* `wf⁻X` = `solver_wf` with conjunct(s) `X` removed (Section 2 numbers them).

---------------------------------------------------------------------------

## 1. Representation layer

### 1.1 Vectors

`vec_rep s v xs` (MsIntVec, `xs :: 32 signed word list`) is proved in
`isabelle/alloc/Vec_Alloc.thy` (`vec_blk`, `vec_fp`, `vec_rep`). The typed
vectors of `minisat_typed_vec.h:13-18` have the same layout (`data`, `size`,
`capacity`) and the same growth code, so they use one generic predicate,
instantiated per element type `T ∈ {MsCRef (=32 word), MsReal_C, MsWatcher_C,
MsWatchList_C}`:

```
tvec_blk[T] s v ≡ blk[T] (data_C s⟦v⟧) (unat (capacity_C s⟦v⟧))
tvec_rep[T] s v (xs :: T list) ≡
  ✓s v ∧ length xs = unat (size_C s⟦v⟧) ∧ length xs ≤ cap ∧ cap * size_of TYPE(T) ≤ addr_card ∧
  (data = NULL ⟶ cap = 0) ∧
  (data ≠ NULL ⟶ 0 < cap ∧ tbl s (ptr_val data) = Some (cap * size_of TYPE(T)) ∧
                  (∀i<cap. ✓s (cell data i))) ∧
  (∀i<length xs. s⟦cell data i⟧ = xs ! i) ∧
  ptr_span v ∩ tvec_blk[T] s v = {}
  where data = data_C s⟦v⟧, cap = unat (capacity_C s⟦v⟧)
```

For `MsIntVec` this is `vec_rep` (whose cells are read through `icell`,
`heap_w32` and `UCAST`). Cells in `[length xs, cap)` are valid but carry no
logical value. All capacities obey `cap ≤ INT_MAX - 1` (reserve limit,
`minisat_vec.c:19-23`, `minisat_typed_vec.c:21-25` and copies), hence every
size fits in `int`; the contracts use this bound for every `(int)` cast of a
size (`(int)n`, `(int)i`, `(int)solver->trail.size`, …).

### 1.2 Literals and lifted Booleans

```
lit_of (x :: 32 signed word) = sint x            (* MsLit.x *)
valid_lit nv l ≡ 0 ≤ l ∧ lit_var l < nv
lbv (a :: 8 word) = (if a = 0 then Some True else if a = 1 then Some False else None)
lbool_eq a b ≡ (b AND 2 ≠ 0 ∧ a AND 2 ≠ 0) ∨ (b AND 2 = 0 ∧ a = b)   (* ms_lbool_equal *)
```

### 1.3 Clauses

```
record cval =
  lits   :: "int list"      (* MsClause.literals *)
  learnt :: bool
  xtra   :: bool            (* has_extra *)
  mark   :: "32 word"       (* unsigned mark: 0 live, 1 deleted in the core *)
  act    :: "32 word"       (* extra.activity, MsRealF bits; opaque *)
  absw   :: "32 word"       (* extra.abstraction *)

clause_rep s c K ≡
  vec_rep s (c→literals) (map of_int (lits K)) ∧
  learnt_C s⟦c⟧ = learnt K ∧ has_extra_C s⟦c⟧ = xtra K ∧ mark_C s⟦c⟧ = mark K ∧
  bits (activity_C (extra_C s⟦c⟧)) = act K ∧ abstraction_C (extra_C s⟦c⟧) = absw K

csize K ≡ 1 + length (lits K) + (if xtra K then 1 else 0)          (* 32-bit words *)
abstraction ls ≡ fold (λl a. a OR (1 << (nat l div 2 mod 32))) ls 0
```

`clause_fp s c ≡ ptr_span c ∪ vec_blk s (c→literals)`.

### 1.4 The arena (clause references → clause records)

The port's arena (`minisat_arena.h:14-31`, `minisat_arena.c`) differs from the
C++ `RegionAllocator`: it is a sorted table of `MsAllocation` slots, each owning
its own literal block; a CRef is the logical 32-bit word offset the C++
allocator would have produced; freed clauses stay readable until the arena is
released (deferred reclamation, as in C++).

```
record aslot =
  cl      :: cval
  ref     :: "32 word"         (* MsAllocation.reference = logical word offset *)
  aw      :: nat               (* allocated_words *)
  freed   :: bool
  reloced :: bool              (* relocated *)
  reloc   :: "32 word"         (* relocation *)
  owner   :: "MsArena_C ptr"   (* relocation_owner *)

record arena_abs =
  slots  :: "aslot list"
  words  :: nat
  wasted :: nat
  xfield :: bool               (* extra_clause_field *)
```

**Ownership predicate** (what release needs; holds in every reachable state,
including failed ones):

```
arena_rep s a A ≡
  ✓s a ∧
  unat (count_C s⟦a⟧) = length (slots A) ∧ length (slots A) ≤ cap ∧
  cap * size_of TYPE(MsAllocation_C) ≤ addr_card ∧
  (T = NULL ⟶ cap = 0) ∧
  (T ≠ NULL ⟶ 0 < cap ∧ tbl s (ptr_val T) = Some (cap * size_of TYPE(MsAllocation_C)) ∧
               (∀i<cap. ✓s (cell T i))) ∧
  unat (words_C s⟦a⟧) = words A ∧ unat (wasted_C s⟦a⟧) = wasted A ∧
  extra_clause_field_C s⟦a⟧ = xfield A ∧
  (∀j<length (slots A). slot_rep s (cell T j) (slots A ! j)) ∧
  disjoint_family (ptr_span a # atab s a # [lblk s a j. j ← [0..<length (slots A)]])
  where T = slots_C s⟦a⟧, cap = unat (capacity_C s⟦a⟧),
        atab s a = blk[MsAllocation_C] T cap,
        lblk s a j = vec_blk s ((cell T j)→clause→literals)

slot_rep s q S ≡
  clause_rep s (q→clause) (cl S) ∧ reference_C s⟦q⟧ = ref S ∧
  unat (allocated_words_C s⟦q⟧) = aw S ∧ freed_C s⟦q⟧ = freed S ∧
  relocated_C s⟦q⟧ = reloced S ∧ relocation_C s⟦q⟧ = reloc S ∧
  relocation_owner_C s⟦q⟧ = owner S

arena_fp s a ≡ ptr_span a ∪ atab s a ∪ ⋃j<count. lblk s a j
```

(`atab` includes the unused slots `[count, cap)`; the literal blocks are only
owned for `j < count`.)

**Logical well-formedness** (maintained by every arena operation):

```
arena_wf A ≡
  (∀j<n. unat (ref (S j)) = (∑k<j. aw (S k)) ∧ aw (S j) = csize (cl (S j))) ∧
  words A = (∑k<n. aw (S k)) ∧ words A ≤ 2^32 - 1 ∧
  wasted A = (∑k ∈ {k<n. freed (S k)}. csize (cl (S k))) ∧ wasted A ≤ words A ∧
  (∀j<n. xtra (cl (S j)) = (learnt (cl (S j)) ∨ xfield A)) ∧
  (∀j<n. length (lits (cl (S j))) ≤ 134217727) ∧                 (* MS_CLAUSE_MAX_LITERALS *)
  (∀j<n. xtra (cl (S j)) ∧ ¬ learnt (cl (S j)) ∧ (∀l∈set (lits (cl (S j))). 0 ≤ l)
          ⟶ absw (cl (S j)) = abstraction (lits (cl (S j))))
  where S j = slots A ! j, n = length (slots A)
```

Consequences used everywhere: references are strictly increasing
(`aw ≥ 1`), so `arena_index` (binary search) is correct; every reference is
`< UNDEF` (because `ref + aw ≤ words ≤ 2^32 - 1` and `aw ≥ 1`), so no clause is
ever confused with `MS_CREF_UNDEF`.

Derived maps:

```
refs A    ≡ ref ` set (slots A)
idx A r   ≡ THE j. j < length (slots A) ∧ ref (slots A ! j) = r
clause A r ≡ cl (slots A ! idx A r)        (* meaningful iff r ∈ refs A *)
live A r  ≡ r ∈ refs A ∧ ¬ freed (slots A ! idx A r) ∧ ¬ reloced (slots A ! idx A r)
cpt s a r ≡ PTR_COERCE(...) &((cell (slots_C s⟦a⟧) (idx A r))→clause)   (* ms_arena_get result *)
```

`cpt` pointers **expire** at every call that can reallocate the slot table:
`ms_arena_alloc`/`arena_reserve_slot` on the same arena, `ms_arena_release`,
`ms_arena_move`, and therefore `ms_arena_reloc` when the arena is the target.

### 1.5 Watch lists

```
type_synonym watcher = "32 word × int"           (* (MsWatcher.reference, blocker.x) *)
wl_rep s w (WL :: (watcher list × bool) list) ≡
  tvec_rep[MsWatchList_C] s w Ls ∧ length Ls = length WL ∧
  (∀i<length WL. tvec_rep[MsWatcher_C] s (ent s w i) (map wenc (fst (WL!i))) ∧
                 dirty_C (Ls!i) = snd (WL!i)) ∧
  disjoint_family (tvec_blk s w # [tvec_blk s (ent s w i). i ← [0..<length WL]]) ∧
  (∀i<length WL. ptr_span w ∩ tvec_blk s (ent s w i) = {})
  where ent s w i = (cell (data_C s⟦w⟧) i)→entries     (* &lists[i].entries *)
wl_fp s w ≡ ptr_span w ∪ tvec_blk s w ∪ ⋃i<|WL|. tvec_blk s (ent s w i)
```

`wref`, `wblk` project a watcher. List `x` (a literal index) holds the clauses
watching `lit_neg x`: a clause `c` is watched in lists `¬c[0]` and `¬c[1]`
(`attach`, `minisat_bcp.c:33-55`). Entries in `[size, capacity)` of the table
(`MsWatchList` records beyond `watches.size`) are uninitialised and not owned.

### 1.6 The order heap

```
heap_rep s h (HS :: int list) (IX :: int list) ≡
  vec_rep s (h→heap) HS ∧ vec_rep s (h→indices) IX ∧
  disjoint (vec_fp s (h→heap)) (vec_fp s (h→indices)) ∧
  distinct HS ∧ (∀k∈set HS. 0 ≤ k ∧ nat k < length IX) ∧
  (∀k<length IX. (k ∈ nat ` set HS ⟶ HS ! nat (IX!k) = int k ∧ 0 ≤ IX!k) ∧
                 (k ∉ nat ` set HS ⟶ IX!k = -1)) ∧
  length HS ≤ INT_MAX - 1
heap_fp s h ≡ vec_fp s (h→heap) ∪ vec_fp s (h→indices)
```

**What is not maintained provably:** the heap order
`heap_ordered R HS ≡ ∀i. 0 < i ∧ i < |HS| ⟶ ¬ R (HS!i) (HS!((i-1) div 2))`.
The comparator `solver_var_order` (`minisat_assign.c:5-10`) compares
activities through the opaque float unit, whose spec only returns *some* bool;
it is not known to be a strict weak order. The heap order therefore only
affects which variable is chosen (a heuristic) and is **excluded from Stage
A**. All heap contracts below are stated on `heap_rep` (a permutation with a
consistent index map), which every heap operation preserves whatever the
comparator returns. A Stage-B/heuristic extension may add `heap_ordered` under
an explicit float-unit assumption.

### 1.7 The queue (`MsRefQueue`)

Used only by the simplifier (`minisat_simp.c`), present in the core TU:

```
queue_rep s q xs ≡
  tvec_rep[MsCRef] s (q→buffer) B ∧ n = length B ∧ 1 ≤ n ∧ f < n ∧ e < n ∧
  xs = (if f ≤ e then take (e - f) (drop f B) else drop f B @ take e B)
  where f = unat (first_C s⟦q⟧), e = unat (end_C s⟦q⟧)
```

The ring has `n` logical slots (`buffer.size`, set directly, `≤ capacity`)
with one slot always unused: `length xs ≤ n - 1`.

### 1.8 The concrete-abstract solver record

> **Formalized (frozen) in `theories/Solver_State.thy`.** Deviations from the
> sketch below, all naming or typing only:
> * Field names of the auxiliary records are prefixed to avoid clashes
>   (`astate.learnt`, the `cl`/`L` notions of 2.1): `cval` fields `c_lits,
>   c_learnt, c_xtra, c_mark, c_act, c_absw`; `aslot` fields `s_cl, s_ref,
>   s_aw, s_freed, s_reloced, s_reloc, s_owner`; `arena_abs` fields `a_slots,
>   a_words, a_wasted, a_xfield`. `s_owner` is the address (`64 word`) of
>   `relocation_owner`, not a C pointer (no C types in the pure layer).
> * `counters`: the `uint64_t` fields are `64 word`; the `int64_t` fields
>   (`simpDB_props`, budgets) and the `int` fields are `int` (their `sint`
>   value), as no signed word type is available without Word_Lib.
> * `settings`: every `MsReal` field (including the heuristic state
>   `var_inc`, `cla_inc`, `max_learnts`, `progress_estimate`, …) is a `64 word`
>   bit pattern; `int` fields are `int`.
> * `hooks` is a record `hook_state` with `int_hook :: ihook` (`IH_Null |
>   IH_External | IH_Other addr`, the rep predicate maps the C function
>   pointer), `int_ctx`, `coll_hook` (address, 0 = NULL), `coll_ctx`.
> * `ar` is `arena_abs` (1.4); `wl` is `(watcher list × bool) list` with
>   `watcher = 32 word × int`.
> * `UNDEF` is `cref_undef`, `INT_MAX` is `ms_int_max`, `abstraction` is
>   `clause_abstraction`; `refs/idx/clause/live` (1.4) are
>   `arefs/aidx/aclause/alive`. `arena_wf` is stated with
>   `sum_list (map s_aw (take j slots))` and a `filter s_freed` sum
>   (equivalent to the `∑` forms). Proved: references are strictly increasing
>   and `< UNDEF` (`arena_ref_mono`, `arena_ref_ne_undef`, `aidx_props`,
>   Implication_Graph.thy).
> * The pure part of `heap_rep` (1.6) is `heap_keys_ok HS IX`; it adds the
>   bound `nat (IX!k) < |HS|` that `HS ! nat (IX!k) = int k` needs.

```
record cst =
  ok :: bool                     failed :: bool
  nv :: nat                      (* number of variables = assigns.size *)
  ass :: "int list"   pol :: "int list"   dec :: "int list"
  seen :: "int list"  lvl :: "int list"   rsn :: "32 word list"
  act :: "64 word list"                             (* MsReal bits, opaque *)
  trail :: "int list" tlim :: "int list"  qh :: nat  tcap :: nat   (* trail capacity *)
  dirties :: "int list"
  wl :: "(watcher list × bool) list"
  ar :: arena_abs
  cls :: "32 word list"  lrn :: "32 word list"       (* clauses, learnts *)
  hp :: "int list"       hix :: "int list"           (* order_heap.heap / .indices *)
  stk :: "int list"  tocl :: "int list"              (* analyze_stack / analyze_toclear *)
  asm :: "int list"  confl :: "int list"  model :: "int list"  addtmp :: "int list"
  ctr :: counters      (* dec_vars, decisions, rnd_decisions, propagations,
                          clauses_literals, learnts_literals, max_literals,
                          tot_literals, conflicts, starts, solves :: 64 word;
                          simpDB_props, conflict_budget, propagation_budget :: 64 sword;
                          simpDB_assigns, learntsize_adjust_cnt :: int *)
  cfg :: settings      (* all MsReal fields, phase_saving, ccmin_mode, restart_first,
                          learntsize_adjust_start_confl, rnd_pol, rnd_init_act,
                          luby_restart, remove_satisfied, verbosity, asynch_interrupt *)
  hooks :: "(fnptr × addr) × (fnptr × addr)"         (* interrupt / collect hook + context *)
```

### 1.9 `solver_rep`: the solver struct at `p`

```
solver_rep s p Σ ≡
  ✓s p ∧
  ok_C s⟦p⟧ = ok Σ ∧ failed_C s⟦p⟧ = failed Σ ∧
  arena_rep s (p→arena) (ar Σ) ∧
  vec_rep s (p→assigns) (ass Σ) ∧ vec_rep s (p→polarity) (pol Σ) ∧
  vec_rep s (p→decision) (dec Σ) ∧ vec_rep s (p→seen) (seen Σ) ∧
  vec_rep s (p→levels) (lvl Σ) ∧ vec_rep s (p→trail) (trail Σ) ∧
  unat (capacity_C (trail_C s⟦p⟧)) = tcap Σ ∧
  vec_rep s (p→trail_lim) (tlim Σ) ∧ vec_rep s (p→dirties) (dirties Σ) ∧
  vec_rep s (p→analyze_stack) (stk Σ) ∧ vec_rep s (p→analyze_toclear) (tocl Σ) ∧
  vec_rep s (p→assumptions) (asm Σ) ∧ vec_rep s (p→conflict) (confl Σ) ∧
  vec_rep s (p→model) (model Σ) ∧ vec_rep s (p→add_tmp) (addtmp Σ) ∧
  tvec_rep[MsCRef] s (p→reasons) (rsn Σ) ∧ tvec_rep[MsReal_C] s (p→activity) (act Σ) ∧
  wl_rep s (p→watches) (wl Σ) ∧
  tvec_rep[MsCRef] s (p→clauses) (cls Σ) ∧ tvec_rep[MsCRef] s (p→learnts) (lrn Σ) ∧
  vec_rep s ((p→order_heap)→heap) (hp Σ) ∧ vec_rep s ((p→order_heap)→indices) (hix Σ) ∧
  unat (qhead_C s⟦p⟧) = qh Σ ∧ nv Σ = length (ass Σ) ∧
  scalars_rep s p Σ ∧                (* ctr, cfg, hooks: field-by-field equalities *)
  less_C (order_heap_C s⟦p⟧) = fnptr solver_var_order ∧    (* moved here from W11 *)
  context_C (order_heap_C s⟦p⟧) = ptr_coerce p ∧
  OWN s p
OWN s p ≡ disjoint_family (ptr_span p # owned_blocks s p) ∧
          (∀B ∈ set (owned_blocks s p). B ≠ {} ⟶ tbl s (base B) = Some (card B))
owned_blocks s p ≡ the data block of each of the 19 vector fields above
                   @ [tvec_blk (p→watches)] @ [entries block of list i | i < |wl|]
                   @ [atab (p→arena)] @ [literal block of slot j | j < count]
sfp s p ≡ ptr_span p ∪ ⋃ (set (owned_blocks s p))
```

`solver_rep` is purely representational: it holds in every reachable state,
including after FAIL (every failure path leaves sizes ≤ capacities and owned
blocks intact — checked function by function below), so `Dead` is enough for
`ms_solver_release`.

**Ghost table exactness** (entry theorem): at the API boundary
`dom (tbl s) = base ` set (owned_blocks s p) ∪ X` where `X` are blocks owned by
the caller (input vectors). Every API contract preserves this with the same `X`
(scratch blocks allocated and freed inside a call, e.g. the local `learned`
vector of `ms_solver_search` or the temporaries of `ms_heap_build`, are gone at
return). Initially (before `ms_solver_init`) the solver owns no block.

---------------------------------------------------------------------------

## 2. Global invariant, abstraction and bridge lemmas

### 2.1 Auxiliary notions

> **Formalized in `Solver_State.thy`** with the state as explicit argument
> (`dl cs`, `lv cs v`, …; the state variable is `cs` because `Σ` is HOL
> syntax). Renamed: `pos` → `tpos`, `L r` → `clits cs r`. Added:
> `G cs ≡ base (α cs)` (L-G), `locked cs r` (L-LOCK), `closed cs S v`
> (L-MIN), `DC cs` (L-SAT-ALL), `ASM cs` (2.3 variants), `valid_lit`,
> `lbool_eq`, and `lit_value A l ≡ word_of_int (A ! lit_var l) XOR sign`
> (the `ms_solver_value` result, `8 word`).

```
M ≡ trail Σ (as int list);   dl ≡ length (tlim Σ)
assigned v ≡ ass Σ ! v ≠ 2
lv v ≡ nat (lvl Σ ! v)
pos v ≡ THE i. i < |M| ∧ lit_var (M!i) = v           (* defined for assigned v *)
tlast ≡ (if tlim Σ = [] then 0 else nat (last (tlim Σ)))
level_at i ≡ card {k. k < dl ∧ nat (tlim Σ ! k) ≤ i}
cl r ≡ clause (ar Σ) r;   L r ≡ lits (cl r)
db_refs ≡ set (cls Σ) ∪ set (lrn Σ)
rootlen ≡ (if tlim Σ = [] then |M| else nat (tlim Σ ! 0))
true_lit l ≡ l ∈ set M;   false_lit l ≡ lit_neg l ∈ set M
```

### 2.2 The abstraction `α :: cst ⇒ astate` (Solver_Invariants.thy)

```
α Σ = ⦇ orig   = map L (cls Σ),
        learnt = map L (lrn Σ),
        root   = take rootlen M,
        trl    = M ⦈
```

`F0` (the input formula: every literal list ever passed to
`ms_solver_add_clause`, in call order, as at call entry) is a ghost parameter
of the top-level theorems; it is not stored in C.

**Abstract invariant with `ok`:**

```
AINV F0 Σ ≡ (ok Σ ⟶ solver_inv F0 (α Σ)) ∧ (¬ ok Σ ⟶ ¬ satisfiable F0)
```

(`solver_inv` alone cannot be kept once `ok` is false: `ms_solver_add_clause`
on a solver with `ok = false` returns without storing the clause, and
`solver_inv (F0 @ [C])` need not hold; unsatisfiability of `F0 @ [C]` does.)

### 2.3 `solver_wf Σ` — conjuncts

The invariant the solver maintains between API calls and at the head of every
iteration of the search loop. Conjuncts are numbered; contracts refer to them.

> **Formalized (frozen) in `Solver_State.thy`** as `solver_wf cs ≡ W0 cs ∧ …
> ∧ W11 cs` (one definition per conjunct, `solver_wfD` projects them).
> Deviations, each noted at its conjunct: W0 adds `|ass| = nv`; W2 states the
> exact value `lvl ! var (M!i) = int (level_at i)`; W8 adds the index bound
> of `heap_keys_ok`; W11 keeps only the hook conditions (the order-heap
> self-reference moves to `solver_rep`). W12 is not a separate definition
> (it is W7's `ok ⟶`).

**W0 Sizes and ranges**

```
¬ failed Σ ∧ nv Σ < (INT_MAX - 1) div 2 ∧
|pol|=|dec|=|seen|=|lvl|=|rsn|=|act|=|hix| = nv ∧ |wl| = 2·nv ∧ tcap ≥ nv ∧
(∀v<nv. ass!v ∈ {0,1,2}) ∧ (∀v<nv. dec!v ∈ {0,1}) ∧
dl ≤ INT_MAX - 1 ∧ (∀x∈set dirties. 0 ≤ x < 2·nv)
```

*Deviation (Solver_State):* also `|ass| = nv`, since `cst` is free-standing
(1.9 states `nv Σ = length (ass Σ)` in `solver_rep`; both are kept).

**W1 Trail and assignment agree**

```
trail_consistent M ∧ (∀l∈set M. valid_lit nv l) ∧
(∀l∈set M. ass ! lit_var l = (if lit_sign l then 1 else 0)) ∧
(∀v<nv. ass!v ≠ 2 ⟶ v ∈ lit_var ` set M)
```

Hence `|M| ≤ nv ≤ tcap`, and `|M| < tcap` whenever an unassigned variable
exists (needed by the capacity test of `ms_solver_unchecked_enqueue`,
`minisat_assign.c:216`).

**W2 Decision levels**

```
sorted (map nat (tlim Σ)) ∧ (∀k<dl. 0 ≤ tlim!k ∧ nat (tlim!k) ≤ |M|) ∧
(∀i<|M|. lv (lit_var (M!i)) = level_at i)
```

(`lvl!v` for unassigned `v` is stale and arbitrary; no contract reads it.)

*Deviation (Solver_State, strengthening):* the last conjunct is
`lvl ! lit_var (M!i) = int (level_at i)` (exact `int` value, so assigned
levels are nonnegative), not `lv … = level_at i`. It holds because
`unchecked_enqueue` writes `(int)trail_lim.size` and no other function changes
the level of an assigned variable.

**W3 Propagation queue**

```
tlast ≤ qh Σ ∧ qh Σ ≤ |M|
```

Consequence: every unpropagated literal (position `≥ qh`) has level `dl`.

**W4 Reasons** (MiniSat's implication graph)

```
∀i<|M|. let l = M!i; v = lit_var l; r = rsn!v in
  (r ≠ UNDEF ⟶ live (ar Σ) r ∧ r ∈ db_refs ∧ L r ! 0 = l ∧
                (∀l'∈set (tl (L r)). lit_neg l' ∈ set (take i M))) ∧
  (r = UNDEF ∧ lv v > 0 ⟶ i = nat (tlim ! (lv v - 1)))
```

So every implied literal is the first literal of a live database clause all of
whose other literals are false *earlier* on the trail (hence at levels
`≤ lv v`), and the only level>0 literals without a reason are decisions (the
first literal of their level). `rsn!v` for unassigned `v` is stale: it may be
any value, including a reference into an arena that no longer exists (see
Finding F6). No contract reads it.

**W5 Clause database**

```
arena_wf (ar Σ) ∧ xfield (ar Σ) = False ∧ (∀j. ¬ reloced (slots (ar Σ) ! j)) ∧
distinct (cls Σ @ lrn Σ) ∧ {r. live (ar Σ) r} = db_refs ∧
(∀r∈set (cls Σ). ¬ learnt (cl r)) ∧ (∀r∈set (lrn Σ). learnt (cl r)) ∧
(∀r∈db_refs. 2 ≤ |L r| ∧ distinct (map lit_var (L r)) ∧
             (∀l∈set (L r). valid_lit nv l) ∧ mark (cl r) = 0) ∧
(∀j. freed (slots (ar Σ) ! j) ⟷ mark (cl (slots (ar Σ) ! j)) = 1)
```

(`xtra = learnt` follows from `arena_wf` and `xfield = False`;
`ms_solver_init` creates the arena with `extra_clause_field = false`,
`minisat_assign.c:38`, and garbage collection targets a fresh arena with
`false`, `minisat_gc.c:52`.)

**W6 Watch-list structure (lazy deletion state)**

```
∀x<2·nv. ∀w∈set (fst (wl!x)).
   wref w ∈ refs (ar Σ) ∧ valid_lit nv (wblk w) ∧
   (live (ar Σ) (wref w) ⟶ x ∈ {lit_neg (L (wref w) ! 0), lit_neg (L (wref w) ! 1)} ∧
                            wblk w ∈ set (L (wref w))) ∧
   (¬ live (ar Σ) (wref w) ⟶ snd (wl!x))                    (* deleted ⟹ list dirty *)
∧ ∀r∈db_refs. ∀k<2. count (map wref (fst (wl ! lit_neg (L r ! k)))) r = 1
∧ ∀x<2·nv. snd (wl!x) ⟶ int x ∈ set dirties
```

This is exactly the lazy-detach state MiniSat keeps: a deleted clause
(`mark = 1`) may still have watchers, but only in lists flagged dirty, and
every dirty list is recorded in `dirties`. Blockers are literals of their
clause, not necessarily one of the two watched literals.

**W7 Two-watched-literal invariant (only required when `ok`)**

```
wl_inv Q Σ ≡ ∀r∈db_refs. ∀k<2.
   lit_neg (L r ! k) ∈ set (take Q M) ⟶
   (∃K∈set (L r). K ∈ set M ∧ lv (lit_var K) ≤ lv (lit_var (L r ! k)))
W7 ≡ ok Σ ⟶ wl_inv (qh Σ) Σ
```

In words: if a watched literal has been falsified *and that falsification has
been propagated*, the clause contains a true literal assigned no later (by
level) than the falsification. This is what MiniSat maintains with blockers
(the blocker or `c[0]` is the witness `K`); it is weaker than "the other
watched literal is true". The level condition makes it stable under
`cancel_until`. Unpropagated falsifications (trail positions `≥ qh`) are
unconstrained; a falsified watched literal of a clause with no true literal
is exactly what `propagate` repairs or reports.

**W8 Heap coverage (lazy)**

```
heap_keys_ok: |hix| = nv ∧ heap index map consistent (as in heap_rep, with HS = hp, IX = hix)
∀v<nv. ass!v = 2 ∧ dec!v = 1 ⟶ int v ∈ set (hp Σ)
```

*Deviation (Solver_State):* `heap_keys_ok HS IX` is the pure part of
`heap_rep` plus `nat (IX!k) < |HS|` for keys present (needed for
`HS ! nat (IX!k) = int k` to mean anything); key membership is written
`int k ∈ set HS`.

The C code keeps **only this inclusion**: the heap may also contain assigned
variables and non-decision variables (they are skipped lazily by
`ms_solver_pick_branch_lit`, `minisat_assign.c:300-303`;
`ms_solver_set_decision_var(…, false)` does not remove, `:182-193`). The heap
order is not part of the invariant (1.6).

**W9 Seen marks**

```
seen Σ = replicate nv 0
```

outside `ms_solver_analyze`, `ms_solver_lit_redundant` and
`ms_solver_analyze_final`. `stk` and `tocl` are scratch: arbitrary contents
(`tocl` keeps stale entries after `analyze`, as in C++).

**W10 Counters**

```
dec_vars = card {v<nv. dec!v = 1}
clauses_literals = (∑r∈set (cls Σ). |L r|) mod 2^64
learnts_literals = (∑r∈set (lrn Σ). |L r|) mod 2^64
```

The last two are statistics; they feed only `simpDB_props`
(`minisat_maintain.c:138-142`). No soundness or safety proof needs them;
they are listed so that detach/attach contracts are complete.

**W11 Hooks and self-reference**

```
less_C (order_heap_C s⟦p⟧) = fnptr solver_var_order ∧ context_C (order_heap_C s⟦p⟧) = ptr_coerce p ∧
interrupt_hook ∈ {NULL, ms_external_interrupt_hook} ∧
collect_hook = NULL                                     (* core-only configuration *)
```

(`collect_hook ≠ NULL` is the SimpSolver override; the core theorems exclude
it. The interrupt hook is a read-only external function, 3.13.)

*Deviation (Solver_State):* `W11 cs ≡ int_hook ∈ {IH_Null, IH_External} ∧
coll_hook = 0`. The first line above (`less = solver_var_order`, `context =
p`) mentions the struct address and C function pointers, which are not in
`cst`; it **must be a conjunct of `solver_rep`** (1.9) instead. Contracts that
need it (heap operations, D9) take it from `solver_rep`.

**W12 `ok`-dependent part** — W7 above; when `¬ ok` the solver only needs
W0–W6, W8–W11 (memory safety and answering FALSE).

**Variants used by contracts**

* **API state**: `API s p Σ F0 ≡ WF s p Σ ∧ tlim Σ = [] ∧ (ok Σ ⟶ qh Σ = |M|) ∧ AINV F0 Σ`.
* **Search-loop state** (head of the `for (;;)` in `ms_solver_search`):
  `SL Σ F0 cc ≡ solver_wf Σ ∧ ok Σ ∧ solver_inv F0 (α Σ) ∧ ASM Σ ∧
   0 < learntsize_adjust_cnt ∧ cc ≤ INT_MAX`, where
  ```
  ASM Σ ≡ (∀i<|M|. rsn!(lit_var (M!i)) = UNDEF ∧ 0 < lv (lit_var (M!i)) ≤ |asm Σ|
                     ⟶ M!i = asm Σ ! (lv (lit_var (M!i)) - 1)) ∧
          (∀k<min dl |asm Σ|. asm Σ ! k ∈ set M ∧ lv (lit_var (asm Σ ! k)) ≤ k + 1)
  ```
  (decisions of the first `|asm|` levels are the assumptions; levels `≤ min dl
  |asm|` have all their assumptions true).
* **Conflict mode** (after `propagate` reported conflict `cr`):
  ```
  CM Σ cr qc ≡ solver_wf⁻W7 Σ ∧ ok Σ ∧ cr ∈ db_refs ∧ (∀l∈set (L cr). false_lit l) ∧
               tlast ≤ qc ∧ qc < |M| ∧ lit_neg (M!qc) ∈ set (L cr) ∧
               qh Σ = |M| ∧ wl_inv qc Σ
  ```
  (`M!qc` is the literal whose watch list produced the conflict; it is at level
  `dl`, so the conflict clause contains a literal of the current level.)

### 2.4 Bridge lemmas (pure HOL, new theory `Implication_Graph.thy`)

These connect the concrete invariant to the abstract theorems. They are stated
over the record `cst` (no heap) and are prerequisites of several work packages.

> **Proved in `theories/Implication_Graph.thy`** (PIDE, no sorry): `L_VAL`,
> `L_LOCK`, `L_ROOT`, `L_G`/`L_G_member`, `L_RES`, `L_RES_root`,
> `L_RES_level0`, `L_MIN`, `L_FINAL_init/skip/decision/reason/exit/root/asm`,
> `L_SAT`, `L_SAT_ALL`, `L_MODEL`, `wf_structural`, `wf_solver_inv_iff`, and
> the corollaries `sat_sound_concrete`, `sat_sound_assumptions_concrete`,
> `sat_sound_ASM`, `unsat_not_ok`, `unsat_root_conflict_concrete`,
> `unsat_level0_conflict`, `unsat_base_concrete`, `unsat_final_concrete`,
> `unsat_final_frontier`. Differences from the statements below:
> * L-ROOT needs only W2 (for `rootlen ≤ |M|`) and `solver_inv`; it is
>   `inv_root_implied` read through `α`, W4 is not used.
> * L-MIN is proved with weaker hypotheses: `Lc` all false, `set K ⊆ set Lc`,
>   `S ⊆` assigned variables, every variable of `set Lc - set K` and of
>   `S - var ` set K` closed w.r.t. `S`. Distinct variables, `Lc!0 ∈ K` and
>   `var ` set Lc ⊆ S ∪ {var (Lc!0)}` are not needed.
> * L-FINAL is the loop invariant `final_inv cs a S i Cf` (`S` = variables
>   with `seen = 1`): `hd Cf = a`; every model of `G` falsifying `tl Cf` and
>   satisfying the trail literals of `S` satisfies `a`; `S` assigned with
>   positions `< i`; `tl Cf` negated decisions (reason UNDEF, level > 0) at
>   positions `≥ i`, in decreasing trail order. One lemma per loop branch
>   (init, not seen, seen decision, seen with reason — the new seen set is
>   `(S ∪ var ` {l ∈ tl (L r). lv l > 0}) - {v}`), exit at `i ≤ rootlen`
>   gives `G ⊨c Cf`, and `L_FINAL_asm` gives `∀l∈tl Cf. ¬l ∈ asm` under
>   `ASM` and `dl ≤ |asm|`. `lv_pos_above_root` shows the
>   `levels <= 0` failure branch (line 218) is unreachable.
> * L-PERM and L-UNIT are `solver_inv_cong` and `inv_add_unit`
>   (Solver_Invariants.thy).

* **L-VAL** (`ms_solver_value` semantics): under W0, W1, for `valid_lit nv l`,
  with `a = ass ! lit_var l XOR (if lit_sign l then 1 else 0)`:
  `lbool_eq a 0 ⟷ true_lit l`, `lbool_eq a 1 ⟷ false_lit l`,
  `lbool_eq a 2 ⟷ ¬ assigned (lit_var l)`. (`2 XOR 1 = 3` is also undef.)
* **L-LOCK**: under W1, W4, W5: `locked r ⟷ (∃v. assigned v ∧ rsn!v = r)` for
  `r ∈ db_refs`, where `locked r ≡ true_lit (L r ! 0) ∧ rsn ! lit_var (L r ! 0) = r`.
* **L-ROOT** (root propagation is entailed): under `solver_inv F0 (α Σ)`, W4:
  for every `i < rootlen`, `F0 ⊨c [M!i]`. Proof: `rsn = UNDEF` at level 0 means
  root enqueue of an entailed unit; otherwise the reason clause is in `db`,
  entailed by `F0` (`inv_db_entailed`), and its other literals are root-false
  (positions `< i`), whose negations are entailed by induction.
* **L-G** (the derivation base of conflict analysis):
  `G Σ ≡ db (α Σ) @ map (λl. [l]) (root (α Σ))`. Under `solver_inv F0 (α Σ)`:
  `∀D∈set (G Σ). F0 ⊨c D` (`inv_db_entailed`, `inv_root_implied`). Hence
  `G Σ ⊨c C ⟹ F0 ⊨c C`. **The existing `inv_learn_from_db` and
  `unsat_sound_assumptions` require `G ⊆ db S` and cannot be used as stated
  (Finding A1);** use `inv_learn` with `F0 ⊨c C` obtained from L-G.
* **L-RES** (one analyze step): if `G ⊨c R`, `lit_neg p ∈ set R`, `r` is the
  reason of `lit_var p` (W4), then `G ⊨c resolve (lit_neg p) R (L r)`; and for
  every root-false literal `q`, `G ⊨c filter (≠ q) R` when `G ⊨c R`
  (resolution with the root unit `[lit_neg q]`).
* **L-MIN** (clause minimisation, both `ccmin_mode` 1 and 2): let `Lc` be a
  list of false literals with distinct variables, `K ⊆ set Lc` with
  `Lc!0 ∈ K`, `S` a set of assigned variables with `lit_var ` set Lc ⊆ S ∪
  {lit_var (Lc!0)}`, and call `v` *closed* if `rsn!v ≠ UNDEF ∧ ∀l∈set (tl (L
  (rsn!v))). lv (lit_var l) = 0 ∨ lit_var l ∈ S`. If every variable of
  `set Lc - K` and of `S - lit_var ` K` is closed, then `G ⊨c Lc ⟹ G ⊨c K`.
  Proof: well-founded induction on `pos` (reason literals are earlier, W4):
  in any model of `G` falsifying `K`, every closed variable's trail literal is
  true, so every literal of `Lc` is false — contradiction.
* **L-FINAL** (analyze_final frontier): see the loop invariant of
  `ms_solver_analyze_final`; at loop exit
  `G ⊨c (p # [lit_neg d. d ← decisions in the cone])`.
* **L-SAT** (where SAT soundness needs the 2WL invariant):
  ```
  solver_wf Σ ∧ ok Σ ∧ qh Σ = |M| ∧ r ∈ db_refs ∧ assigned (lit_var (L r ! 0))
    ⟹ ∃l∈set (L r). l ∈ set M
  ```
  Proof: if `L r ! 0` is true, done. Otherwise it is false and (as `qh = |M|`)
  its falsification is propagated, so W7 (`k = 0`) gives a true `K ∈ L r`.
  Corollary **L-SAT-ALL**: if moreover every variable of every clause of
  `cls Σ` is a decision variable (`DC Σ ≡ ∀r∈set (cls Σ). ∀l∈set (L r).
  dec ! lit_var l = 1`) and every decision variable is assigned, then
  `∀C∈set (orig (α Σ)). ∃l∈set C. l ∈ set (trl (α Σ))` — the premise of
  `sat_sound` / `sat_sound_assumptions`. Only clause positions 0 are used; the
  `k = 1` half of W7 is needed for its preservation by `propagate`.
* **L-PERM** (abstract-layer addition): `list_all2 (λC D. set C = set D) (orig
  S) (orig S') ∧ list_all2 … (learnt S) (learnt S') ∧ root/trl equal ⟹
  solver_inv F0 S ⟷ solver_inv F0 S'`. Needed because `propagate` permutes the
  literals of database clauses (`minisat_bcp.c:181,197-198`) and `reduce_db`
  permutes `learnts`.
* **L-UNIT** (abstract-layer composition for unit input clauses, never stored):
  `inv_add_clause` with `C' = [[l]]`, then `inv_root_enqueue l`, then
  `inv_remove_satisfied` dropping `[l]` (satisfied by the new root literal).
* **L-MODEL**: for `m = ass Σ` at a SAT point and any `σ` with
  `∀v<nv. m!v ≠ 2 ⟶ σ v = (m!v = 0)`, `extends σ M` holds (W1).

---------------------------------------------------------------------------

## 3. Function contracts

Layer numbers follow `isabelle/PLAN.md`. "Callees" lists the specs used.
Static functions are listed with their file. External prototypes (allocator
wrappers, float unit, report, hooks) are specified in 3.13.

### Layer 0 — primitives and containers

#### 3.0.1 Literal / lbool primitives (`minisat_types.c`)

All are pure (state unchanged, no guard):

| Function | Lines | Contract |
|---|---|---|
| `ms_mk_lit(var, sign, out)` | 7-13 | pre `✓s out`. If `var < 0 ∨ var > (INT_MAX - sign) div 2`: `False`, `t = s`. Else `True`, `t = s` except `out⟦x⟧ := 2·var + sign` (`= mk_lit (nat var) sign`); the bound excludes signed overflow. Frame `ptr_span out`. |
| `ms_lit_neg(p)` | 15 | `x XOR 1` (= `lit_neg` on `x ≥ 0`; also flips sentinels) |
| `ms_lit_xor(p, b)` | 16 | `x XOR b` |
| `ms_lit_equal`, `ms_lit_less` | 17-18 | `x = y`, `x < y` (signed) |
| `ms_lit_sign(p)` | 19 | `x AND 1 ≠ 0` (= `lit_sign` for `x ≥ 0`) |
| `ms_lit_var(p)` | 20 | `x >> 1`; contract only for `x ≥ 0`: result `int (lit_var x)`. Every core call site passes a validated non-negative literal (see 4.5, item 6). |
| `ms_lit_to_int`, `ms_lit_from_int` | 21-22 | identity |
| `ms_lbool_from_bool(b)` | 24 | `¬b` as 0/1 |
| `ms_lbool_equal(a, b)` | 25-29 | `lbool_eq a b` (1.2) |
| `ms_lbool_xor(a, b)` | 30-34 | `a XOR b` |
| `ms_lbool_and`, `ms_lbool_or` | 35-46 | table lookup `(0xF7F755F4 >> (2a + 8b)) AND 3` resp. `0xFCFCF400`; on `{0,1,2}` this is strong Kleene ∧/∨. Pre `a, b ≤ 3` (shift amount `< 32`). |

#### 3.0.2 `MsIntVec` (`minisat_vec.c`) — proved

`ms_vec_init`, `reserve`, `push`, `get`, `set`, `pop`, `shrink`, `grow_to`,
`copy`, `clear` are proved in `Vec_Alloc.thy` with the contracts listed in
`isabelle/alloc/README.md` ("Proved specifications"), including loop
invariants `grow_inv` (`grow_to`, lines 87-88, measure `size - i`) and
`copy_inv` (`copy`, 99-100, measure `src.size - i`). Remaining:

* `ms_vec_move(src, dst)` (115-122): pre `vec_rep s src xs`, `vec_rep s dst ys`,
  footprints disjoint or `src = dst`. Post: `src = dst ⟹ t = s`; else
  `vec_rep t dst xs ∧ vec_rep t src [] ∧ vec_blk t src = {}`, dst's old block
  freed (table entry removed, untyped), `lframe (vec_fp s src ∪ vec_fp s dst)`.
  Callees `clear` (deallocate), `init`.

`Vec_Alloc.thy` was proved for the copy `isabelle/alloc/minisat_vec.c`; the
core TU uses `c/minisat_vec.c` with `ms_realloc_ints`, which differs only in
the split of `v->data[v->size++] = x` already present in `c/` — re-run the
proofs on the core TU (WP0).

#### 3.0.3 Typed vectors (`minisat_typed_vec.c`)

For `T ∈ {cref, real, watcher, watch_list}` the functions are textually the
`MsIntVec` ones at element type `T` and get the **same contracts** with
`tvec_rep[T]` in place of `vec_rep` and `ms_realloc_T`/`ms_free_T` in place of
the int wrappers:

| Function | Lines | Contract source |
|---|---|---|
| `ms_cref_vec_init / reserve / push / clear` | 10, 17-38, 40-48, 50-58 | `ms_vec_init/reserve/push/clear` |
| `ms_real_vec_init / reserve / clear` | 60, 67-88, 90-98 | same |
| `ms_watcher_vec_init / reserve / push / clear` | 100, 107-128, 130-138, 140-148 | same |
| `ms_watch_list_vec_init / reserve / clear` | 150, 157-178, 180-188 | same, plus: `reserve` copies the `MsWatchList` records, so the **ownership of each nested entries block moves with the record** (realloc copies `min(old,new)` bytes, `realloc_rel`); `clear(…, true)` frees only the table, **not** the nested blocks (caller frees them first, `ms_solver_release`). |

`reserve` failure (`min_capacity > limit`, `add > limit - cap`, or
`ms_realloc_T = NULL`): `False`, `t = s`. Success: `True`, contents and size
unchanged, `cap ≥ min_capacity`, `lframe (vec_fp s v ∪ vec_blk t v)`,
`fresh_in s (vec_fp s v) (vec_blk t v)`; `min_capacity ≤ cap ⟹ t = s`.
`push` failure: `size ≥ INT_MAX - 1` or reserve failure, `t = s`.

#### 3.0.4 Order heap (`minisat_heap.c`)

Generic heap contracts are parameterised by the comparator call. For the
solver instance the comparator is `solver_var_order` (3.2.1), whose
precondition requires keys `< |act|`; heap keys are `< |hix| = nv = |act|`
(W0, W8), which discharges it. In the generic statements below write
`CMP_OK s h ≡ ∀x y. x ∈ keys ∧ y ∈ keys ⟶ comparator call at (x,y) is
defined, returns some bool and leaves the state unchanged`.

* **`heap_percolate_up(h, i)`** (static, 15-30). Pre: `heap_rep s h HS IX`
  except possibly at the hole, precisely `heap_rep s h HS IX`, `i < |HS|`,
  `CMP_OK`. Post: `heap_rep t h HS' IX'` with `mset HS' = mset HS`,
  `|IX'| = |IX|`, `lframe (vec_blk heap ∪ vec_blk indices)`.
  Loop (18-27): with `x = HS!i₀`, state `(H, IXc, i)`:
  `i ≤ i₀ ∧ mset (H[i := x]) = mset HS ∧ (∀k<|H|. k ≠ i ⟶ IXc ! nat (H!k) = int k) ∧
   (∀k. k ∉ nat ` set HS ⟶ IXc!k = -1) ∧ keys of H valid`;
  measure `i` (parent `(i-1) div 2 < i`). After the loop the writes at 28-29
  restore the full index map.
* **`heap_percolate_down(h, i)`** (static, 34-54). Same pre/post. Loop (37-51):
  same invariant with `i₀ ≤ i < |H|`; measure `|H| - i` (child `> i`).
  `i*2+1` cannot overflow: `|H| ≤ INT_MAX - 1` and the arithmetic is `size_t`.
* **`ms_heap_init(h, less, ctx)`** (56-63): pre `✓s h`. Post
  `heap_rep t h [] []`, fields `less, context` stored; returns `less ≠ NULL`.
  Frame `ptr_span h`.
* **`ms_heap_contains(h, key)`** (65-68): pure; `key ≥ 0 ∧ nat key < |IX| ∧ IX!key ≥ 0`
  (= `key ∈ set HS` under `heap_rep`).
* **`ms_heap_get(h, i, out)`** (70-73): `ms_vec_get` on `h→heap`.
* **`ms_heap_insert(h, key)`** (75-87). Pre `heap_rep s h HS IX`, `CMP_OK` (with
  `key` valid for the comparator). Post: if `key < 0 ∨ key ≥ INT_MAX-1 ∨ key ∈
  set HS ∨ |HS| ≥ INT_MAX-1 ∨ less = NULL`: `False ∧ t = s`. Else either
  `True ∧ heap_rep t h HS' IX'` with `mset HS' = mset HS + {#key#}` and
  `|IX'| = max |IX| (key+1)`; or `False` (allocation failure) with
  `heap_rep t h HS IX'`, `IX' = IX @ replicate _ (-1)` (the reverse-index
  domain may have grown before `reserve` failed). For the solver
  (`key < nv = |IX|`) `|IX'| = |IX|` in both cases. Callees `ms_vec_grow_to`,
  `ms_vec_reserve`, `heap_percolate_up`.
* **`ms_heap_decrease` / `ms_heap_increase`** (89-103): if `key ∉ set HS`:
  `False, t = s`; else `True`, percolate up/down, `heap_rep` with same mset.
* **`ms_heap_update`** (105-112): absent → `ms_heap_insert`; present →
  percolate up then down (`True`).
* **`ms_heap_remove_min(h, out)`** (114-127): pre `✓s out` disjoint from
  `heap_fp`. `HS = []`: `False, t = s`. Else `True`, `out⟦⟧ := HS!0`,
  `heap_rep t h HS' IX'` with `mset HS' = mset HS - {#HS!0#}`.
* **`ms_heap_build(h, ns)`** (129-155). Pre `heap_rep s h HS IX`,
  `vec_rep s ns NS`, `ns = h→heap` or `vec_fp s ns` disjoint from `heap_fp`.
  Post: if `less = NULL`: `False, t = s`. If `distinct NS ∧ ∀k∈set NS. 0 ≤ k <
  |IX|`: `True ∧ heap_rep t h HS' IX` with `mset HS' = mset NS` (modulo
  allocation failure of the two copies, which gives `False ∧` heap
  unchanged); otherwise `False`, heap contents unchanged (temporaries freed,
  `goto fail`, 151-154). Loops: (138-139) `∀k<i. new_ix ! nat (HS!k) = -1`,
  measure `|HS| - i`; (140-145) `∀k<i. new_ix ! nat (NS!k) = int k ∧ distinct
  (take i NS)` and all other keys `-1`, measure `|NS| - i`; (148-149) heapify:
  `heap_rep` with `mset = mset NS`, measure `i`. The temporary vectors are
  stack locals (`MsIntVec new_heap, new_indices`), so their blocks are fresh
  and freed or moved before return.
* **`ms_heap_clear(h, d)`** (157-162): all keys removed (`IX` entries reset to
  -1, loop invariant `∀k<i. IX ! nat (HS!k) = -1`, measure `|HS| - i`); heap
  array cleared/deallocated per `d`. Not used by the core solver.
* **`ms_heap_release(h)`** (164-168): both blocks freed.

#### 3.0.5 Queue (`minisat_queue.c`; simplifier only)

| Function | Lines | Contract |
|---|---|---|
| `queue_index(q, off)` | 4-8 | pure; pre `n ≥ 1`, `first < n`, `off < n`: returns `(first + off) mod n` without overflow |
| `ms_queue_init(q)` | 10-17 | `True ∧ queue_rep t q []` (n = 1) or `False` with `q→buffer` empty and releasable |
| `ms_queue_size(q)` | 19-23 | `length xs` |
| `ms_queue_get/set(q, i, …)` | 25-37 | `i < |xs|`: read/write `xs!i`; else `False, t = s` |
| `ms_queue_peek` / `ms_queue_pop` | 39-50 | head / `tl xs`; empty → `False, t = s` |
| `ms_queue_insert(q, v)` | 52-80 | `n = 0`: `False`. Room: `xs @ [v]`, same buffer. Full: new buffer of `n + ⌈n/2⌉` slots (overflow-checked), copy loop (72-73; invariant `∀k<i. data!k = xs!k`, measure `count - i`), `xs @ [v]`, old block freed; allocation failure `False, t = s`. |
| `ms_queue_clear(q, d)` | 82-94 | `xs := []`; `¬d ∧ cap > 0`: same block, `n := 1`; else fresh init, failure leaves old queue |
| `ms_queue_release(q)` | 96-100 | block freed, empty |

#### 3.0.6 Arena (`minisat_arena.c`) and clauses (`minisat_clause.c`)

These are Layer 1 in PLAN.md but have no solver dependency; listed here.

* **`arena_index(a, r)`** (static, 6-18): pure. Pre `arena_rep s a A`, `arena_wf
  A`. Returns `idx A r` if `r ∈ refs A`, else `SIZE_MAX`. Loop (9-15):
  `low ≤ high ≤ n ∧ (∀k<low. ref_k < r) ∧ (∀k. high ≤ k < n ⟶ r ≤ ref_k)`,
  measure `high - low`. `mid = low + (high-low)/2` has no overflow.
* **`arena_reserve_slot(a)`** (static, 22-38): `count < cap`: `True, t = s`.
  `cap ≥ SIZE_MAX / sizeof(MsAllocation)`: `False`. Else `ms_realloc_allocations`
  to `min(limit, cap + cap/2 + 1)`: success `True`, `arena_rep t a A` with a
  larger table, **all `cpt` pointers into this arena expire**, slot contents
  (including ownership of literal blocks) copied; failure `False, t = s`.
* **`ms_arena_init(a, x)`** (40-46): `arena_rep t a ⦇slots=[], words=0,
  wasted=0, xfield=x⦈`, `arena_wf`. Frame `ptr_span a`.
* **`ms_arena_alloc(a, lits, learnt, ref)`** (48-79). Pre: `arena_rep s a A`,
  `arena_wf A`, `vec_rep s lits ls`, `✓s ref` with `ptr_span ref` disjoint
  from `arena_fp s a` (and from the literal vector's block). `lits` may be the
  literal vector of a slot of `a` (the copy is taken before the table grows,
  62-67). Let `x = learnt ∨ xfield A`, `w = 1 + |ls| + x`. Post:
  * `|ls| > 134217727` or `w > 2^32 - 1 - words A` (overflow-checked, 51-56) or
    `ms_clause_create` fails (some `l < 0` except the private non-learnt
    extra unit `[-2]`, or allocation) or `arena_reserve_slot` fails:
    `False`, `A` unchanged, `ref` unchanged, every temporary block freed.
  * otherwise `True`, `ref⟦⟧ = of_nat (words A)`, `arena_rep t a A'`, `arena_wf A'`,
    `A' = A⦇slots := slots A @ [⦇cl = ⦇lits = ls, learnt, xtra = x, mark = 0,
    act = 0, absw = (if x ∧ ¬learnt then abstraction ls else 0)⦈, ref =
    words A, aw = w, freed = False, reloced = False, reloc = UNDEF, owner =
    NULL⦈], words := words A + w⦈`; the new literal block is fresh.
  * Frame: `arena_fp s a ∪ arena_fp t a ∪ ptr_span ref`. `cpt` pointers expire.
  * Callees `ms_clause_create`, `ms_clause_release`, `arena_reserve_slot`.
* **`ms_arena_get / ms_arena_get_const(a, r)`** (81-91): pure; returns `cpt s a r`
  if `r ∈ refs A`, else `NULL`. Freed clauses are returned (deferred
  reclamation); callers that need a live clause must check.
* **`ms_arena_relocated(a, r)`** (93-97): pure; `r ∈ refs A ∧ reloced (slot r)`.
* **`ms_arena_free(a, r)`** (99-111): if `r ∉ refs A ∨ freed ∨ reloced` or
  `csize (clause A r) > words - wasted`: `False, t = s`. Else `True`,
  `freed := True`, `wasted += csize (clause A r)`, `arena_wf` preserved.
  Frame: `atab ∪ ptr_span a`.
* **`ms_arena_reloc(src, refp, tgt)`** (113-141). Pre: `arena_rep` and
  `arena_wf` of `A` at `src` and `B` at `tgt`, footprints disjoint,
  `✓s refp` disjoint from both footprints (a watcher cell, a reasons cell, or
  a root-vector cell). Let `r = refp⟦⟧`. Post:
  * `src = tgt` or `r ∉ refs A`: `False`, `t = s`.
  * `reloced (slot r)`: if `owner = tgt ∧ reloc ∈ refs B`: `True`,
    `refp⟦⟧ := reloc`, nothing else changes; else `False, t = s`.
  * otherwise `ms_arena_alloc(tgt, &slot.clause.literals, learnt, …)`; on
    failure `False`, `A`, `B`, `r` unchanged; on success `True`, `B' = B`
    plus a slot holding `lits`, `learnt`, `mark` of the source clause,
    `act` copied iff learnt, `xtra = learnt ∨ xfield B`, abstraction
    recomputed when `xtra ∧ ¬learnt`; source slot gets `reloced := True,
    reloc := words B, owner := tgt`; `refp⟦⟧ := words B`.
  * Note: `freed` is **not** checked (as in C++); `solver_wf` guarantees that
    only live clauses are relocated.
* **`ms_arena_release(a)`** (143-149): pre `arena_rep s a A` (no `arena_wf`
  needed). Post: every literal block `j < count` and the table freed (table
  entries removed, bytes untyped), `arena_rep t a ⦇[], 0, 0, xfield A⦈`.
  Loop (145-146): `∀k<i. literal block k freed ∧ vec_rep … []`, blocks
  `[i, count)` still owned; measure `count - i`. Repeatable.
* **`ms_arena_move(src, dst)`** (151-158): `src = dst`: no-op. Else
  `release(dst)`, `dst := src` (struct copy: ownership moves), `src :=
  empty(xfield src)`.
* **`ms_clause_calc_abstraction(c)`** (clause.c 3-22): pre `clause_rep s c K`.
  `¬xtra ∨ learnt`: `False, t = s`. `lits = [-2]`: `absw := 1 << 31`,
  `True`. Some `l < 0`: `False`, `t = s` (the local is written back only at
  the end). Else `absw := abstraction (lits)`, `True`. Loop (14-19):
  `i ≤ |lits| ∧ (∀k<i. 0 ≤ lits!k) ∧ a = abstraction (take i lits)`,
  measure `|lits| - i`. Shifts are unsigned and `< 32`.
* **`ms_clause_create(lits, x, learnt, out)`** (24-46): pre `vec_rep s lits ls`,
  `out` valid uninitialised `MsClause` storage disjoint from `vec_fp s lits`.
  Post `True`: `clause_rep t out ⦇ls, learnt, x, 0, 0, absw⦈` with `absw =
  (if x ∧ ¬learnt then abstraction ls else 0)` (for `[-2]`: `1 << 31`), new
  block fresh. `False`: `out` holds some releasable `clause_rep t out K`
  (literal vector possibly allocated), caller must `ms_clause_release`.
  Failure conditions: a negative literal other than the private unit `[-2]`
  with `x ∧ ¬learnt`, or `ms_vec_copy` allocation failure. Loop (33-36):
  `∀k<i. 0 ≤ ls!k ∨ private-unit case`, measure `|ls| - i`.
* **`ms_clause_subsumes(c, o, out)`** (48-88; simplifier only): pre both
  `clause_rep`, `out` disjoint. `learnt c ∨ learnt o ∨ ¬xtra c ∨ ¬xtra o`:
  `False, t = s`. Otherwise `True` and `out⟦⟧ = subs (lits c) (lits o)` where
  `subs` is the functional version of the nested loop (size/abstraction
  pre-test gives `ERROR (-1)`; first loop: for each `p` in `c` the first `q`
  in `o` with `p = q` or (no flip yet ∧ `p = ¬q`, which records `p`); a `p`
  without match gives `ERROR`; else the recorded literal or `UNDEF (-2)`).
  Semantic lemma: `out = -2 ⟹ set (lits c) ⊆ set (lits o)`; `out = l ≥ 0 ⟹
  set (lits c) - {l} ⊆ set (lits o) ∧ lit_neg l ∈ set (lits o)`. Loops:
  outer `∀k<i. lits c ! k matched`, measure `|c| - i`; inner `∀k<j. no match
  at k`, measure `|o| - j`. The split of the `||` chain (52-59) is the
  AutoCorres2 workaround of PLAN item 6a; behaviour unchanged.
* **`ms_clause_strengthen(c, p)`** (90-103; simplifier only): `¬xtra ∨ learnt`
  or `p ∉ set lits`: `False, t = s`. Else `lits := remove1 p lits`, then the
  result of `ms_clause_calc_abstraction`. **Note:** a `False` from that call
  comes after the literal was removed (only possible for a clause containing
  a negative literal, excluded by `arena_wf`/`solver_wf`). Loops: search
  `j ≤ |lits| ∧ p ∉ set (take j lits)`, measure `|lits| - j`; shift
  `lits' = take j₀ lits @ drop (j₀+1) (take j lits) @ drop j lits`-style
  invariant, measure `|lits| - j`.
* **`ms_clause_release(c)`** (105-108): literal block freed, `lits := []`;
  repeatable.

### Layer 2 — assignment (`minisat_assign.c`)

#### 3.2.1 `solver_var_order(ctx, x, y)` (static, 5-10)

Pre: `ctx = ptr_coerce p`, `solver_rep s p Σ`, `0 ≤ x, y < |act Σ|`. Post:
`t = s`, result `ms_real_gt (act!x) (act!y)` (opaque). No bounds check in the
C code: the heap invariant (keys `< |hix| = nv = |act|`) is the only
justification. Reached only through `[[calls(solver_var_order)]]`
(`MS_HEAP_LESS_CALLEES`).

#### 3.2.2 `solver_random(solver, out)` (static, 13-32)

Pre: `solver_rep`, `¬failed`, `✓s out` disjoint from `sfp` (a stack `MsReal`).
Post: either `True`, `random_seed` updated (opaque), `out⟦⟧` some value with
`ms_real_ge out 0 ∧ ms_real_lt out 1` returned true by the float unit; or
FAIL (seed outside `[0, 2147483647²]`, quotient check, or result range
check). Frame: `random_seed`, `out`, `failed`.

#### 3.2.3 `ms_solver_init(p)` (34-97)

Pre: `✓s p` (storage), `tbl s` has no entry inside `ptr_span p`. Post:
`solver_rep t p Σ₀` with `ok, ¬failed, nv = 0`, all lists empty, `qh = 0`,
`xfield = False`, counters 0 except `simpDB_assigns = -1`, budgets `-1`,
settings as in 60-92 (exact bit patterns of `minisat_real.h`), hooks NULL,
heap `less = solver_var_order`, `context = p`; `solver_wf Σ₀`;
`API t p Σ₀ []` (`α Σ₀ = ⦇[],[],[],[]⦈`, `inv_init`). No allocation:
`tbl t = tbl s`. Frame `ptr_span p`. The return value of `ms_heap_init` is
ignored (it is `True`).

#### 3.2.4 `ms_solver_release(p)` (99-126)

Pre: `solver_rep s p Σ` (live or `Dead`). Post: every block in
`owned_blocks s p` freed exactly once (table entries removed, bytes
untyped), `solver_rep t p Σ⁰` with all vectors empty (`data = NULL`), arena
empty, `failed = True`; repeatable (a second call frees only NULLs).
Frame `sfp s p`. Loop (102-103): `∀k<i. entries block of list k freed ∧ its
vector empty`, lists `[i, |wl|)` unchanged; measure `|wl| - i`. Callees:
`*_clear(…, true)`, `ms_heap_release`, `ms_arena_release`.
(Only lists `< watches.size` own an entries block, 1.5.)

#### 3.2.5 `ms_solver_new_var(p, sign, eligible, out)` (128-172)

Pre: `solver_rep s p Σ`; if `¬failed`: `solver_wf Σ` (any level), `✓s out`
disjoint from `sfp`. Post:
* `failed Σ`: `False, t = s`.
* `n = nv ≥ (INT_MAX-1) div 2`: FAIL.
* success: `True`, `out⟦⟧ = n`, `Σ' = Σ` except `nv := n+1`, `ass @[2]`,
  `pol @[sign]`, `dec @[eligible]`, `seen @[0]`, `lvl @[0]`, `rsn @[UNDEF]`,
  `act @[a]` (`a = 0`, or a random value × 1e-5 when `rnd_init_act`),
  `wl @ [([],False), ([],False)]`, `hix @[-1]`, then if `eligible`: `int n`
  added to `hp`, `dec_vars + 1`; `tcap ≥ n+1`; `random_seed` may change.
  `solver_wf Σ'`, `α Σ' = α Σ`, `AINV` and `W7` unchanged (new lists empty,
  new variable unassigned), `ASM` unchanged.
* any reserve/`solver_random`/`set_decision_var` failure: FAIL. Failure after
  the size updates (`set_decision_var`) leaves initialised new entries, so
  `solver_rep` holds.
* Loops: (137-139) over the local array `vectors[5]` of field pointers:
  `∀k<i. cap (vectors!k) ≥ n+1`, contents unchanged, measure `5 - i`;
  (154-157) `∀k∈[2n, i). entries k initialised empty, ¬dirty`, measure
  `2(n+1) - i`; (165-166) sizes `[0,i)` updated, measure `5 - i`.
* Callees: `ms_vec_reserve`, `ms_vec_grow_to`, typed reserves,
  `solver_random`, `ms_watcher_vec_init`, `ms_solver_set_decision_var`.

#### 3.2.6 `ms_solver_set_polarity(p, v, sign)` (174-180)

`failed ∨ v < 0 ∨ v ≥ nv`: FAIL (note: also sets `failed` on an already failed
solver). Else `True`, `pol[v] := sign`; `solver_wf`, `α` unchanged.

#### 3.2.7 `ms_solver_set_decision_var(p, v, e)` (182-193)

`failed ∨ v` out of range: FAIL. `e ∧ v ∉ hp`: `ms_heap_insert` (failure →
FAIL). Then `dec_vars` adjusted (`+1` if `e ∧ dec!v = 0`, `-1` if `¬e ∧
dec!v = 1`), `dec[v] := e`. Post: `True`, `solver_wf` (W8: `e ⟹ v ∈ hp`;
`¬e` leaves `v` in the heap — lazily), `α` unchanged. Note: `e = False` can
break the configuration condition `DC` of the SAT theorem.

#### 3.2.8 `ms_solver_value(p, l, out)` (195-203)

Pure except `out`. `failed ∨ l < 0 ∨ lit_var l ≥ nv`: `False`, `t = s`
(**`failed` is not set**; callers convert this to FAIL). Else `True`,
`out⟦⟧ = (ass ! lit_var l) XOR sign l`, and L-VAL holds.

#### 3.2.9 `ms_solver_new_decision_level(p)` (205-210)

Pre `WF`. `failed` or push failure (`|tlim| ≥ INT_MAX - 1`, allocation): FAIL.
Else `True`, `tlim := tlim @ [|M|]`. Preserves `solver_wf` **provided
`qh = |M|`** (W3 needs `qh ≥ new tlast = |M|`); every caller has just run
`propagate` without conflict. `α` unchanged (if `tlim` was `[]`,
`rootlen` stays `|M|`). `ASM` preserved iff the caller makes the new level an
assumption level correctly (search_decide).

#### 3.2.10 `ms_solver_unchecked_enqueue(p, l, r)` (212-225)

Pre `WF s p Σ` with `solver_wf⁻{W4 for the new literal}`. Checks: `value` ok
and `lbool_eq value 2`, `|M| < tcap`, `r = UNDEF ∨ r ∈ refs A`; any failure:
FAIL. Post `True`: `Σ' = Σ` except `ass[v] := sign l`, `rsn[v] := r`,
`lvl[v] := dl`, `trail := M @ [l]` (`v = lit_var l`). W1, W2, W3 (new position
`≥ qh`), W6, W8 (only unassigned variables constrained), `wl_inv (qh Σ)`
(premises only concern positions `< qh`) preserved; W4 at position `|M|` is
the **caller's obligation** (reason clause live in `db_refs`, `L r ! 0 = l`,
other literals false; or `r = UNDEF` and either `dl = 0` or `|M| = last tlim`,
i.e. a decision). Abstract: `trl := trl @ [l]`; if `dl = 0` also `root :=
root @ [l]` — `inv_push` (level > 0) or `inv_root_enqueue` (level 0, caller
supplies `F0 ⊨c [l]`, e.g. by L-ROOT).

#### 3.2.11 `ms_solver_enqueue(p, l, r)` (227-235; simplifier only)

`value` fails: FAIL. `l` true: `True, t = s`. `l` false: `False`, `t = s`,
**`failed` not set** (callers must test `failed` to tell this from an error).
Unassigned: as `ms_solver_unchecked_enqueue`.

#### 3.2.12 `ms_solver_cancel_until(p, level)` (237-259)

Pre: `WF` (in conflict mode `CM` is also allowed, see search_conflict).
* `failed ∨ level < 0`: FAIL.
* `level ≥ dl`: `True, t = s`.
* otherwise, with `b = nat (tlim!level)`, `last = nat (last tlim)`: `True`,
  `trail := take b M`, `tlim := take level tlim`, `qh := b`; for every
  `i ∈ [b, |M|)`, with `v = lit_var (M!i)`: `ass[v] := 2`; `pol[v] := sign
  (M!i)` iff `phase_saving > 1 ∨ (phase_saving = 1 ∧ i > last)`; if `dec!v =
  1` then `int v ∈ hp'`. `rsn`, `lvl` of unassigned variables are left stale.
* Heap insertion failure: FAIL. This is a real allocation path: `new_var`
  reserves heap capacity `nv`, but `ms_heap_build` (via
  `rebuild_order_heap`) replaces the heap array by a copy whose capacity is
  only that of the rebuilt key list, so a later insertion may reallocate.
  (`grow_to` on `hix` is a no-op since `v < |hix|`.)
* Abstract: `trl := take b trl`; `root` unchanged (`b ≥ rootlen`):
  **refines `inv_backtrack`** (`prefix root (take b M)`, `prefix (take b M) M`).
* Invariants: W1–W4 (positions `< b` keep their reasons, which point to
  earlier positions), W3 (`qh = b ≥ new tlast`), W8 (re-insertion),
  `wl_inv b` (Section 2.3: for a premise at position `< b` the witness has a
  level `≤` that of the falsification, hence position `< b`); from `CM Σ cr
  qc` with `level < dl`: `b ≤ tlast ≤ qc`, so `wl_inv b` holds and the conflict
  mode ends. `ASM` preserved (levels `≤ level` untouched).
* Loop (245-254), counter `c` from `|M|` down to `b`:
  `b ≤ c ≤ |M| ∧ (∀i∈[c,|M|). ass ! lit_var (M!i) = 2 ∧ phase rule applied ∧
   (dec ! lit_var (M!i) = 1 ⟶ lit_var (M!i) ∈ set hp)) ∧
   (∀i<c. ass ! lit_var (M!i) unchanged) ∧ heap_rep ∧ trail data, sizes unchanged`
  (distinct trail variables make the per-position updates independent);
  measure `c`.
* Callees `ms_lit_var/sign`, `ms_heap_contains`, `ms_heap_insert`.

#### 3.2.13 `ms_solver_var_bump(p, v, inc)` (261-274)

`failed ∨ v` out of range: FAIL. `act[v] := act[v] + inc` (opaque); if the
float unit says `> 1e100`: every `act[i]` and `var_inc` rescaled (opaque);
if `v ∈ hp`: `ms_heap_decrease` (returns `True`). Post `True`, `solver_wf`
and `α` unchanged (heap: same mset). Loop (268): `i ≤ nv`, measure `nv - i`.

#### 3.2.14 `ms_solver_var_decay(p)` (276-282)

`failed`: `False, t = s`. Else `True`, `var_inc` updated (opaque).

#### 3.2.15 `ms_solver_pick_branch_lit(p, out)` (284-312)

Pre `WF`, `✓s out` disjoint. Post:
* `failed`: `False, t = s`. Any `solver_random`, `ms_heap_get`, float-index
  conversion, `ms_heap_remove_min` or `ms_mk_lit` failure: FAIL (the
  `index.ok`/`ms_heap_get` test at 296 is reachable only if the opaque float
  unit misbehaves).
* `True ∧ out⟦⟧ = -2` (`MS_LIT_UNDEF`): `∀v<nv. dec!v = 1 ⟶ assigned v` (from
  W8: the loop ends with an empty heap).
* `True ∧ out⟦⟧ = mk_lit v s'`: `v < nv`, `¬assigned v`, `dec!v = 1`;
  `set hp' ⊆ set hp`; every removed `u ∈ set hp - set hp'` is assigned, or
  `dec!u = 0`, or `u = v`; so W8 holds for every variable except `v` (which
  the caller assigns at once).
* Counters `rnd_decisions`, `random_seed` may change. `α`, trail unchanged.
* The holder `MsIntSlot next` (288) replaces an address-taken `int` local
  (PLAN item 6b); `next.value` is the variable.
* Loop (300-303): `heap_rep ∧ set hp' ⊆ set hp ∧ (∀u∈set hp - set hp'.
  assigned u ∨ dec!u = 0) ∧ (next = -1 ∨ 0 ≤ next < nv)`; measure
  `|hp'| + (if next = -1 ∨ assigned next ∨ dec!next = 0 then 1 else 0)`.
* Callees `solver_random`, `ms_heap_get`, `ms_heap_remove_min`, `ms_mk_lit`,
  float unit.

### Layer 3 — clause attachment and propagation (`minisat_bcp.c`)

#### 3.3.1 `watch_index(list, r)` (static, 4-10)

Pure. Returns the least `i` with `wref (ws!i) = r`, or `|ws|`. Loop invariant
`∀k<i. wref (ws!k) ≠ r`, measure `|ws| - i`.

#### 3.3.2 `watch_remove(list, r)` (static, 13-21)

`r` absent: `False`, unchanged. Else `True`, `ws := take i ws @ drop (i+1) ws`
(first occurrence). Shift loop (18): `entries' = take i₀ ws @ map (λk. ws!(k+1))
[i₀..<i] @ drop i ws`, measure `|ws| - i`.

#### 3.3.3 `clause_watches(p, r, a, b)` (static, 25-38)

`a, b` are address-taken `size_t` locals of the caller (unsigned: not affected
by PLAN 6b). FAIL unless `¬failed`, `r ∈ refs A`, `|L r| ≥ 2`, `0 ≤ L r ! 0,
L r ! 1 < |wl|`. Else `True`, `a⟦⟧ = lit_neg (L r ! 0)`, `b⟦⟧ = lit_neg (L r !
1)` (the third range test, 35, is implied since `|wl| = 2·nv` is even).

#### 3.3.4 `ms_solver_attach_clause(p, r)` (40-59)

Pre `WF⁻{W5,W6,W7 for r}`: `r` live, in `db_refs` or about to be added by the
caller, no watcher of `r` anywhere. FAIL on `clause_watches` failure or
reserve failure. Post `True`: `wl[a] @ [(r, L r ! 1)]`, `wl[b] @ [(r, L r !
0)]` (if `a = b` both into one list — impossible under W5 distinctness, but
handled: reserve `+2`, 47); `learnts_literals` or `clauses_literals += |L r|`.
Establishes W6 for `r`; **W7 for `r` is the caller's obligation**. `α`
unchanged. Callees `clause_watches`, `ms_arena_get_const`,
`ms_watcher_vec_reserve`.

#### 3.3.5 `ms_solver_detach_clause(p, r, strict)` (61-86)

Pre `WF`, `r ∈ db_refs`. `clause_watches` failure: FAIL.
* `strict`: remove the first watcher of `r` from `wl[a]` and from `wl[b]`
  (absent → FAIL). Simplifier only.
* lazy: reserve `dirties` for the lists not yet dirty (failure → FAIL), set
  both lists dirty, append each newly dirty index to `dirties` (no
  duplicates are introduced).
* counters `-= |L r|` (64-bit wrap, statistics).
Post: `solver_wf` except W6/W5 for `r` (watchers of `r` remain in now-dirty
lists, `r` still live): the caller (`ms_solver_remove_clause`) completes the
deletion. `α` unchanged.

#### 3.3.6 `ms_solver_locked(p, r, out)` (88-99)

FAIL if `failed`, `r ∉ refs A`, `|L r| = 0`, or `value (L r ! 0)` fails. Else
`True`, `out⟦⟧ = (lbool_eq value 0 ∧ rsn ! lit_var (L r ! 0) = r)`;
by L-LOCK this is `∃v. assigned v ∧ rsn!v = r`. `t = s` otherwise.

#### 3.3.7 `ms_solver_satisfied(p, r, out)` (101-113)

FAIL if `failed`, `r ∉ refs A`, or some literal fails `value`. Else `True`,
`out⟦⟧ = (∃l∈set (L r). true_lit l)`. Loop (105-110): `∀k<i. ¬ true_lit (L
r ! k)`, measure `|L r| - i`.

#### 3.3.8 `ms_solver_remove_clause(p, r)` (115-126)

Pre `WF`, `r ∈ db_refs`, and **`locked r ⟹ lv (lit_var (L r ! 0)) = 0`** (the
reason of a level>0 literal must not be erased, or W4's "UNDEF at level>0 is a
decision" breaks; in the core only `remove_satisfied` at level 0 removes
possibly locked clauses, `reduce_db` removes only unlocked ones). Post `True`:
lazy detach (3.3.5); if locked: `rsn[lit_var (L r ! 0)] := UNDEF`; `mark :=
1`; `ms_arena_free` (`freed := True`, `wasted += csize`; failure → FAIL).
State: `solver_wf` holds **with `r` deleted from its root vector**, which the
caller (`remove_satisfied`, `reduce_db`) does next; `α` changes only when the
caller compacts the vector. Callees: detach, locked, `ms_arena_get`,
`ms_arena_free`.

#### 3.3.9 `ms_solver_clean_watch(p, x)` (128-143)

FAIL if `failed` or `x ∉ [0, |wl|)`, or a watcher's reference is not in
`refs A`. Else `True`, `wl[x] := (filter (λw. mark (clause A (wref w)) ≠ 1)
ws, False)`. Loop (135-139): `j ≤ i ≤ |ws| ∧ take j E = filter P (take i ws)
∧ drop i E = drop i ws`, measure `|ws| - i`.

#### 3.3.10 `ms_solver_clean_all_watches(p)` (145-156)

`failed`: `False, t = s`. Invalid entry in `dirties`: FAIL. Post `True`:
every list with `dirty` set is cleaned, `dirties := []`, no list dirty; W6 now
says every watcher refers to a live clause. Loop (149-153): `i ≤ |dirties| ∧
(∀k<i. ¬ snd (wl ! dirties!k)) ∧ (∀x. snd (wl!x) ⟶ int x ∈ set (drop i
dirties)) ∧ lists cleaned so far = filter of their originals`, measure
`|dirties| - i`. (`lists` is cached; `clean_watch` never reallocates the
table.)

#### 3.3.11 `ms_solver_propagate(p, confl_out)` (158-227)

The key Layer-3 obligation.

**Pre:** `WF s p Σ`, `ok Σ`, `wl_inv (qh Σ) Σ` (i.e. W7), `✓s confl_out`
disjoint from `sfp`. (Called from `add_clause`, `simplify`, `search`; in all
three `ok` holds.)

**Post (`True`):** let `M' = trail Σ'`.
1. `clean_all_watches` happened: no dirty list, `dirties' = []`.
2. `M = take |M| M'` (trail extended), `tlim` unchanged, every new literal
   `M'!i` (`i ≥ |M|`) has `lvl = dl`, `rsn` a live clause in `db_refs` with
   W4 at position `i`. `qh' = |M'|`.
3. Database clauses are permuted in place (only positions 0, 1, k change);
   `set (L' r) = set (L r)` for all `r`; no other clause field changes; `cls`,
   `lrn`, `ar` slots/counters otherwise unchanged.
4. `confl_out⟦⟧ = UNDEF`: `solver_wf Σ'` with `wl_inv |M'|` (full propagation).
5. `confl_out⟦⟧ = cr ≠ UNDEF`: `CM Σ' cr qc` for the position `qc` of the
   literal being processed when the conflict was found (`qh Σ ≤ qc`).
6. `propagations += k`, `simpDB_props -= k` where `k` is the number of
   processed trail literals (overflow-checked, 221-222: `k ≤ nv`, so only the
   `simpDB_props` underflow test can fire; it gives FAIL).
7. Abstract: `α Σ'` is `α Σ` with `trl` extended by the new literals and, if
   `dl = 0`, `root` extended likewise; clauses changed only by L-PERM. Each
   level-0 enqueue is an `inv_root_enqueue` with `F0 ⊨c [l]` by L-ROOT; each
   level>0 enqueue an `inv_push`.

**Failure:** FAIL (invalid literal/watch index, missing clause, `|L r| < 2`,
`L r ! 1 ≠ ¬p` after the swap — i.e. a violated W6 —, push failure, enqueue
failure, counter underflow).

**Frame:** `trail`, `ass`, `rsn`, `lvl`, `qh`, watcher blocks and sizes,
literal order of database clauses, `dirties`, dirty flags, `propagations`,
`simpDB_props`, `failed`, `confl_out`.

**Loop invariants.** Let `M₀, q₀` be trail and `qh` at entry (after
`clean_all`), `E` the entries array of the list being processed.

*Outer loop* (164-220), state `(Σ, confl, num_props)`:
```
PO ≡ solver_wf⁻W7 Σ ∧ (∀x. ¬ snd (wl!x)) ∧ dirties = [] ∧
     M₀ = take |M₀| M ∧ tlim = tlim₀ ∧ (∀i∈[|M₀|, |M|). lv (lit_var (M!i)) = dl ∧ W4 at i) ∧
     num_props = qh - q₀ ∧ clause sets unchanged (L-PERM) ∧
     (confl = UNDEF ∧ wl_inv qh Σ ∨ confl ≠ UNDEF ∧ CM Σ confl qc for some qc)
```
measure `nv - qh` (`qh` strictly increases, `qh ≤ |M| ≤ nv`).

*Inner loop* (171-218) over the watchers of `p = M!(qh-1)` (list index
`x = p`), state `(i, j, E, Σ, confl)`, `end` = initial size:
```
PI ≡ j ≤ i ≤ end ∧ drop i (take end E) = drop i ws₀ ∧
     the logical list of x is take j E @ drop i (take end E)        (size field still = end) ∧
     W6 holds for the logical lists (moved watchers are in other lists, never in x) ∧
     wl_inv' Σ ≡ ∀r∈db_refs. ∀k<2. lit_neg (L r ! k) ∈ set (take qh M) ∧
                  ¬(L r ! k = lit_neg p ∧ r ∈ wref ` set (drop i (take end E)))
                  ⟶ ∃K∈set (L r). true_lit K ∧ lv (lit_var K) ≤ lv (lit_var (L r ! k)) ∧
     new trail literals satisfy W4 ∧ lv (lit_var p) = dl ∧
     (confl = UNDEF ∨ (qh = |M| ∧ CM-facts for confl with qc = qh₀ - 1))
```
measure `end - i`. Facts used per branch: blocker true (175) — witness the
blocker (`∈ L r` by W6), its level `≤ dl = lv p`; swap (181) — keeps
`{c0,c1}`; `first` true (189) — witness `first`; moved (194-209) — the new
watch `L r ! 1` is not false, so its premise is void, and `index ≠ p.x` (203)
holds because a non-false literal is not `¬p` (trail consistency) — this also
keeps the cached `entries` pointer valid; unit (217) — enqueue `first` with
reason `r` (W4: `L r ! 0 = first`, others false at earlier positions), witness
`first` at level `dl`; conflict (213-216) — all literals false, `qh := |M|`.

*k loop* (194-209): `2 ≤ k ≤ |L r| ∧ (∀k'∈[2,k). false_lit (L r ! k')) ∧
¬moved`, measure `|L r| - k`.

*tail copy* (216): `j ≤ i ≤ end ∧ logical list = take j E @ drop i (take end E)`,
measure `end - i`.

**Callees:** `ms_solver_clean_all_watches`, `ms_solver_value`,
`ms_arena_get`, `ms_watcher_vec_push`, `ms_solver_unchecked_enqueue`.

### Layer 4 — conflict analysis (`minisat_analyze.c`)

Common precondition **AC** (analysis context): `WF s p Σ` minus W7 (analysis
runs in conflict mode) with W1–W4 intact, `seen Σ = replicate nv 0` on entry,
the out vectors disjoint from `sfp` (stack or caller-owned) and not aliasing
`analyze_stack`/`analyze_toclear`.

#### 3.4.1 `analysis_var(p, l)` (static, 8-15)

`failed ∨ l < 0 ∨ l div 2 ≥ nv`: `failed := True`, returns `-1` (= FAIL
effect; callers return `False` at once). Else returns `l div 2` (`= int
(lit_var l)`), `t = s`. Replaces an `int` out-parameter (PLAN item 6b).

#### 3.4.2 `analysis_abstract_level(p, v)` (static, 18-21)

Pure, pre `v < nv`: `1 << (nat (lvl!v) mod 32)` (unsigned).

#### 3.4.3 `ms_solver_clause_bump(p, r)` (23-40)

FAIL unless `¬failed`, `r ∈ refs A`, `learnt`, `xtra`. `act(r)` updated
(opaque, float→double→float). If the float unit reports `> 1e20`: for every
`r' ∈ lrn` (each must be learnt with extra, else FAIL) `act(r')` rescaled and
`cla_inc` rescaled. Post `True`, `solver_wf`, `α` unchanged. Loop (32-36):
`i ≤ |lrn| ∧ ∀k<i. lrn!k valid learnt`, measure `|lrn| - i`.

#### 3.4.4 `ms_solver_clause_decay(p)` (42-47)

`failed`: `False, t = s`; else `cla_inc` updated (opaque).

#### 3.4.5 `ms_solver_lit_redundant(p, q, absl, out)` (49-90)

Pre: AC except `seen` (called inside `analyze`); `q` false
(`false_lit q`), `lv (lit_var q) > 0`, `rsn ! lit_var q ≠ UNDEF`; let `S =
{v. seen!v = 1}`, `TC = tocl Σ`, `top = |TC|`, with `S ⊆ lit_var ` set TC`.

Post (`True`):
* `out = True`: `S' ⊇ S`, `tocl' = TC @ N` with `lit_var ` set N = S' - S`
  (newly marked, all false, level > 0, `rsn ≠ UNDEF`), and every
  `v ∈ (S' - S) ∪ {lit_var q}` is **closed** w.r.t. `S'`:
  `∀l∈set (tl (L (rsn!v))). lv (lit_var l) = 0 ∨ lit_var l ∈ S'`.
* `out = False`: `seen' = seen`, `|tocl'| = top`, `take top tocl' = TC`.
* `stk` scratch. Everything else unchanged.

Failure: FAIL (`analysis_var`, missing reason clause, push failure).

Loops:
* outer (57-87), state `(stk, S', tocl')`:
  `S ⊆ S' ∧ tocl' = TC @ N ∧ lit_var ` set N = S' - S ∧
   (∀l∈set stk. false_lit l ∧ lv (lit_var l) > 0 ∧ rsn ! lit_var l ≠ UNDEF ∧
     lit_var l ∈ (S' - S) ∪ {lit_var q}) ∧
   (∀v∈(S' - S) ∪ {lit_var q}. v ∉ lit_var ` set stk ⟶ closed S' v)` —
  except for the variable popped in the current iteration, closed after the
  inner loop; measure (Stage B) `2·(nv - card S') + |stk|`.
* inner (65-86): `∀k∈[1,i). lv (lit_var (c!k)) = 0 ∨ lit_var (c!k) ∈ S'`,
  measure `|c| - i`.
* reset (76-80): `∀k∈[top, j). seen ! lit_var (tocl'!k) = 0`, measure `|tocl'| - j`.

Callees `analysis_var`, `ms_arena_get_const`, `ms_vec_push`,
`analysis_abstract_level`.

#### 3.4.6 `ms_solver_analyze(p, cr, learned, bj)` (92-199)

**Pre:** AC, `CM Σ cr qc` (so `cr ∈ db_refs`, all literals false, a literal of
level `dl` in `L cr`), `dl ≥ 1`, `vec_rep s learned []` (local of
`search_conflict`), `✓s bj` (the `MsIntSlot` field, disjoint).

**Post (`True`):** with `Lc = learned'` and `G = G Σ` (L-G):
1. `G ⊨c Lc`.
2. `Lc ! 0 = lit_neg u` for the first UIP `u`: `u ∈ set M`, `lv (lit_var u)
   = dl`; `∀l∈set (tl Lc). false_lit l ∧ 0 < lv (lit_var l) < dl`.
3. `distinct (map lit_var Lc)`.
4. `bj⟦⟧ = (if |Lc| = 1 then 0 else lv (lit_var (Lc ! 1)))` and `∀l∈set (drop 2
   Lc). lv (lit_var l) ≤ bj⟦⟧`; hence `bj⟦⟧ < dl`.
5. `seen' = replicate nv 0`.
6. Trail, `ass`, `rsn`, `lvl`, `tlim`, `qh`, `cls`, `lrn`, clause literals
   unchanged; may change: `act`, `hp` (same mset), `var_inc` no, `cla_inc`,
   learnt activities, `tocl` (= `Lc₀ @ marked`), `stk`, `max_literals`,
   `tot_literals`. `CM Σ' cr qc` still holds.

**Failure:** FAIL (`failed`, `dl = 0`, `learned ≠ []`, missing conflict/reason
clause, scan exhausted or `path_count = 0` — unreachable under CM/W4 —,
callee failure).

**Loop invariants.** Write `Cur = {v. seen!v = 1 ∧ lv v = dl}`,
`R(p, Lt) = (if p = UNDEF then L cr else lit_neg p # Lt @ [lit_neg (M ! pos
v). v ∈ Cur])` (`learned = 0 # Lt`).

*do-while* (99-127), at the head of the body, state `(confl, p, index,
path_count, learned, seen)`:
```
AI ≡ learned = 0 # Lt ∧ (∀l∈set Lt. false_lit l ∧ 0 < lv (lit_var l) < dl ∧ seen ! lit_var l = 1) ∧
     distinct (map lit_var Lt) ∧
     {v. seen!v = 1} = lit_var ` set Lt ∪ Cur ∧ card Cur = path_count ∧
     (∀v∈Cur. pos v < index) ∧ index ≤ |M| ∧
     (p = UNDEF ⟶ confl = cr ∧ Lt = [] ∧ Cur = {} ∧ index = |M|) ∧
     (p ≠ UNDEF ⟶ p = M!index ∧ lv (lit_var p) = dl ∧ seen ! lit_var p = 0 ∧
                   confl = rsn ! lit_var p ∧ G ⊨c R(p, Lt))
```
At the bottom (before `while (path_count > 0)`) the same with the new `p`;
exit (`path_count = 0`): `Cur = {}`, `G ⊨c lit_neg p # Lt`, line 128 writes
`Lc₀ = lit_neg p # Lt`. Measure (Stage B): `index` (strictly decreases, the
found position is below every remaining `Cur` position).

*clause loop* (103-113), `j` from `j₀ = (p = UNDEF ? 0 : 1)`: the clause `c =
L confl` has `c!0 = p` when `p ≠ UNDEF` (W4) and all `c!k` (`k ≥ j₀`) false at
positions `< index`;
`∀k∈[j₀, j). lv (lit_var (c!k)) = 0 ∨ c!k ∈ set (Lt @ [lit_neg (M ! pos v). v
∈ Cur])`, the AI bookkeeping (seen = vars Lt ∪ Cur, `path_count = card Cur`)
maintained, `Lt` only grows, `Cur` grows by variables at positions `<
index`; measure `|c| - j`. After the loop, L-RES gives `G ⊨c R'` for the
resolvent (resolve on `p` with `c`, then drop root-false literals).

*index scan* (116-122): `∀i'∈[index, index₀). seen ! lit_var (M!i') = 0`,
measure `index`.

*minimisation* (131-170), with `Lc₀` fixed and `S = {v. seen!v = 1}` growing:
* abstract levels (133-138): `absl = OR {bit (lv (lit_var (Lc₀!k))). 1 ≤ k < i}`,
  measure `|Lc₀| - i`.
* ccmin 2 (139-149): `1 ≤ kept ≤ i ≤ |Lc₀| ∧ take kept learned = Lc₀!0 #
  [kept literals of Lc₀[1..i)] ∧ drop i learned = drop i Lc₀ ∧ every dropped
  variable and every variable of S - lit_var ` set Lc₀ is closed w.r.t. S ∧
  S ⊆ lit_var ` set tocl ∧ lit_var ` set (tl Lc₀) ⊆ S`; measure `|Lc₀| - i`.
* ccmin 1 (151-169): same, closure w.r.t. `S = lit_var ` set (tl Lc₀)`
  (unchanged); inner loop (160-167) `∀k'∈[1,k). lv (lit_var (c!k')) = 0 ∨ seen`,
  measure `|c| - k`.
* `ccmin_mode ∉ {1,2}`: nothing dropped (170).
* At the end L-MIN gives `G ⊨c Lc` for `Lc = take kept learned`.

*backjump* (176-184): `1 ≤ max_i < i ≤ |Lc| ∧ ∀k∈[1,i). lv (lit_var (Lc!k)) ≤
lv (lit_var (Lc!max_i))`, measure `|Lc| - i`. The swap (188-189) yields
post 4.

*clear* (192-197): `∀k<j. seen ! lit_var (tocl!k) = 0 ∧ {v. seen!v = 1} ⊆
lit_var ` set (drop j tocl)`, measure `|tocl| - j`; gives post 5.

**Callees:** `ms_vec_push`, `ms_arena_get_const`, `ms_solver_clause_bump`,
`analysis_var`, `ms_solver_var_bump` (heap via `solver_var_order`),
`ms_vec_copy`, `analysis_abstract_level`, `ms_solver_lit_redundant`.

#### 3.4.7 `ms_solver_analyze_final(p, a', conflict)` (201-235)

**Pre:** AC (no conflict mode needed), `a'` a true literal (`a' ∈ set M`;
the caller passes `¬a` for a false assumption `a`), `conflict = p→conflict`
(solver-owned, distinct from `stk`/`tocl`).

**Post (`True`):** `confl' = Cf` with `Cf ! 0 = a'`; every `l ∈ set (tl Cf)`
is `lit_neg d` for a decision `d` (`d ∈ set M`, `rsn ! lit_var d = UNDEF`,
`lv (lit_var d) > 0`), in decreasing trail order; `G ⊨c Cf`; `seen' =
replicate nv 0`; nothing else changes. If `dl = 0`: `Cf = [a']` and
`G ⊨c [a']` (root unit).

**Failure:** FAIL (`analysis_var`, push failure, a reason-less seen literal at
level 0 — 218-219, unreachable since positions `≥ tlim!0` have level ≥ 1,
missing clause).

**Loop** (211-232), `i` from `|M|` down to `first = tlim!0`, frontier
`Fr = {v. seen!v = 1 ∧ pos v < i}`:
```
(∀σ. models σ G ∧ (∀l∈set (tl Cf). lit_true σ (lit_neg l)) ∧ (∀v∈Fr. lit_true σ (M ! pos v))
     ⟶ lit_true σ a') ∧
(∀v. seen!v = 1 ⟶ pos v < i ∧ (lv v > 0 ∨ v = lit_var a')) ∧
(∀l∈set (tl Cf). lit_neg l is a decision at a position ≥ i)
```
measure `i`. Inner loop (223-228): reason literals `[1, j)` with level > 0 are
seen (they are at positions `< i - 1`), measure `|c| - j`. At exit the
frontier lies in the root part, whose literals are root units in `G`
(L-FINAL).

**Callees:** `analysis_var`, `ms_vec_push`, `ms_arena_get_const`.

For the UNSAT-under-assumptions theorem: with `a' = ¬a` and `ASM`
(decisions at levels `≤ dl < |asm|` are assumptions),
`∀l∈set Cf. lit_neg l ∈ set (asm Σ)`, and `F0 ⊨c Cf` by L-G; then
`final_conflict_unsat_under` gives `¬ sat_under F0 (asm Σ)`.

### Layer 5 — search support, database maintenance, input

#### 3.5.1 Budget and interrupt (`minisat_search.c`)

| Function | Lines | Contract |
|---|---|---|
| `budget_at(count, delta)` | 7-11 | pure: `sint (count + ucast delta)` computed without implementation-defined conversion |
| `ms_solver_within_budget(p)` | 13-18 | `¬failed ∧ ¬interrupted ∧ (cb < 0 ∨ conflicts < cb) ∧ (pb < 0 ∨ propagations < pb)`; state unchanged except what the interrupt hook may do (nothing, 3.13) |
| `ms_solver_interrupted(p)` | 20-25 | `asynch_interrupt ∨ (hook ≠ NULL ∧ hook(ctx))`; hook called through `[[calls(ms_external_interrupt_hook)]]` |
| `ms_solver_set_conf_budget / set_prop_budget(p, d)` | 27-39 | `failed`: `False, t = s`; else budget `:= budget_at(counter, d)` |
| `ms_solver_budget_off(p)` | 41-46 | both budgets `-1` |
| `ms_solver_interrupt(p, b)` | 48-53 | `asynch_interrupt := b` |

None changes `α` or the invariants.

#### 3.5.2 `search_power(base, e)` (57-60), `ms_solver_luby(base, i, out)` (83-97), `ms_solver_progress_estimate(p, out)` (62-81)

* `search_power`: pure, `e = 0 ⟹ ONE`, else `ms_real_pow base (from_int e)`.
* `ms_solver_luby`: `i < 0 ∨ i = INT_MAX`: `False, t = s` (no `failed`; caller
  `solve` FAILs). Else `True ∧ out⟦⟧ = search_power base (luby_seq i)` where
  `luby_seq` is the functional reading of the two loops; the `size = 0 ∨
  sequence = 0` exit (91) is unreachable but returns `False`. Loops: (88)
  `size = 2^(seq+1) - 1`, measure `2^32 - size` (no `uint32` overflow:
  `x + 1 ≤ 2^31`); (89-94) `x < size`, `size = 2^(seq+1) - 1`, measure `size`.
* `ms_solver_progress_estimate`: `failed ∨ dl > INT_MAX` or a malformed
  separator: FAIL (unreachable under W2). Else `True`, `out⟦⟧` some value
  (opaque). Loop (68-76): `i ≤ dl + 1 ∧ begin = (i = 0 ? 0 : boundary of level
  i-1) ∧ begin ≤ |M|`, measure `dl + 1 - i`. `(int)i` is in range (`i ≤ dl ≤
  INT_MAX`).

#### 3.5.3 Garbage collection (`minisat_gc.c`)

**`ms_solver_reloc_all(p, tgt)`** (4-41).

Pre: `WF s p Σ` (W4, W5, W6 essential; any level), `arena_rep s tgt B₀` with
`B₀ = ⦇[],0,0,False⦈`, `tgt` disjoint from `sfp` (a stack local of
`garbage_collect`), no source slot relocated (W5).

Post (`True`): `clean_all_watches` happened; there is an injective
`ρ :: 32 word ⇀ 32 word` with `dom ρ = db_refs` such that
* target `B'` has exactly `|db_refs|` slots, `arena_wf B'`, and for every
  `r ∈ db_refs`: `clause B' (ρ r)` has the same `lits`, `learnt`, `mark` and
  (if learnt) `act` as `clause A r`, `xtra = learnt`; the slots appear in
  relocation order (watch lists in index order, then trail reasons, then
  `lrn`, then `cls`, as in C++ `relocAll`);
* source slots `r ∈ dom ρ` are `reloced`, `reloc = ρ r`, `owner = tgt`; other
  source slots unchanged;
* every watcher reference `r` becomes `ρ r` (blockers unchanged); every
  `rsn ! lit_var (M!i)` (`i < |M|`) `≠ UNDEF` becomes `ρ` of itself (under
  W4/L-LOCK every such reason is locked, so the branch 26-31 always
  relocates); `cls' = map ρ cls`, `lrn' = map ρ lrn`;
* `rsn!v` of unassigned `v` unchanged (stale, still referring to the source
  arena).
* Therefore, reading clauses through `B'`: `α` is unchanged, and W4–W7 hold
  with `ar := B'` and the rewritten references.

Failure: FAIL; references may be partly rewritten into `tgt`; `Dead`
(the caller releases `tgt`).

Loops (state includes the partial map `ρc = {(ref, reloc) | reloced}`
recorded in the source slots):
* watches (9-14): `∀k<i. ∀w∈set (fst (wl!k)). wref w ∈ ran ρc` (rewritten),
  list `i` rewritten on `[0, j)`, the rest unchanged; `ρc` injective, `dom ρc
  ⊆ db_refs`, `B` holds exactly the copies of `dom ρc`; measure
  `(|wl| - i, |ws_i| - j)` lexicographic.
* trail (16-33): positions `< i` rewritten; measure `|M| - i`.
* learnts (35-36), clauses (38-39): prefix rewritten; measures `|lrn| - i`,
  `|cls| - i`.

Callees `ms_solver_clean_all_watches`, `ms_arena_reloc`,
`ms_arena_get_const`, `ms_arena_relocated`, `ms_solver_locked`.

**`ms_solver_garbage_collect(p)`** (43-61).

Pre `WF s p Σ`. `failed`: `False, t = s`. `collect_hook ≠ NULL`: external
call (excluded by W11 in the core configuration). Otherwise: `target` (stack
`MsArena`) initialised, `reloc_all`; on failure `ms_arena_release(&target)`
and FAIL (both arenas released or owned: `Dead`); success: optional report
(opaque I/O, 3.13), `ms_arena_move(&target, &arena)` frees the old arena (all
old literal blocks and the old table). Post `True`: `solver_wf Σ'` with
`ar Σ' = B'` (`wasted = 0`, `words = ∑ csize`), references rewritten by `ρ`,
no dirty list, `α Σ' = α Σ`, `AINV`, `W7`, `ASM`, `CM`-freedom preserved.
Frame: arena, all CRef containers (watchers, `rsn`, `cls`, `lrn`),
`dirties`, dirty flags; old blocks freed, new blocks fresh.

**`ms_solver_check_garbage(p, frac)`** (63-69). `failed` or `¬(frac ≥ 0)`
(NaN or negative): FAIL. Otherwise either `t = s, True` or the
`ms_solver_garbage_collect` post (the float comparison is opaque, so both
outcomes must be allowed).

#### 3.5.4 Database maintenance (`minisat_maintain.c`)

**`reduction_less(p, x, y)`** (static, 5-11): pure. Pre: `x, y ∈ refs A`
(**no NULL check in the code**: the caller must have validated both).
Result `|L x| > 2 ∧ (|L y| = 2 ∨ realf_lt (act x) (act y))` (opaque part).

**`reduction_sort(p, refs, n)`** (static, recursive, 15-47). Pre: `refs` points
to `n` valid CRef cells inside the `learnts` block, every element in `refs
A`. Post: `True` or `False`; in both cases the `n` cells hold a permutation of
their initial contents (`mset` preserved) and nothing else changes. No
ordering property is claimed (comparator opaque, possibly not a strict weak
order); memory safety relies only on the explicit scan guards (23, 26, 31).
Measures: recursion `n`; outer `while (n > 15)`: `n` (`n -= i` with `0 < i <
n`, or `n := i < n`); `for (;;)` partition: `j` (each round decrements `j` at
least once; `j = 0` returns); `while (i < n …)`: `n - i`; do-while: `j`;
selection sort (40-45): `n - i`, inner `n - j`. Invariants: `i ≤ n`, `j ≤ n`,
after the swap `i < j`, `mset` of the `n` cells preserved, `pivot ∈ refs A`.

**`ms_solver_remove_satisfied(p, roots)`** (49-64). Pre `WF s p Σ`, `dl = 0`,
`ok`, `qh = |M|` (only called by `simplify`, after propagation), `roots ∈
{p→clauses, p→learnts}` (else FAIL). Post `True`: `roots' = filter (λr. ¬ (∃l∈L
r. true_lit l)) roots`, each removed clause went through
`ms_solver_remove_clause` (allowed: level 0), `solver_wf` (W7 untouched for
the kept clauses), abstract: for `clauses` **refines
`inv_remove_satisfied`** (removed clauses have a literal on the trail, which
equals the root at level 0); for `learnts` **refines `inv_reduce`**. Loop
(55-61): `kept ≤ i ≤ |roots| ∧ take kept R = filter (¬sat) (take i roots₀) ∧
drop i R = drop i roots₀ ∧ the removed ones are deleted (freed, mark 1,
lazily detached)` and `solver_wf` with the logical root vector `take kept R @
drop i R`; measure `|roots| - i`. Callees `ms_solver_satisfied`,
`ms_solver_remove_clause`.

**`ms_solver_rebuild_order_heap(p)`** (66-84). `failed`: `False, t = s`. Post
`True`: `mset (hp') = mset [int v. v ← [0..<nv], dec!v = 1 ∧ ass!v = 2]`, W8
exact; push/`ms_heap_build` failure: FAIL (local vector freed in all cases).
Loop (72-80): `variables = [int v. v ← [0..<i], dec!v = 1 ∧ ass!v = 2]`,
measure `nv - i`; `v > INT_MAX` never holds.

**`ms_solver_reduce_db(p)`** (86-114). Pre `WF s p Σ`, `ok`, `qh = |M|`,
`solver_inv F0 (α Σ)` (any level). Post:
* `failed`: `False, t = s`.
* `n = |lrn| = 0`: the `ms_solver_check_garbage` post.
* validation (95-99): some learnt reference invalid / not learnt / no extra /
  `|L| < 2`: FAIL (unreachable under W5).
* sort failure: FAIL.
* otherwise `lrn'` is a sub-list of a permutation of `lrn` that contains every
  `r` with `|L r| ≤ 2` and every locked `r`; every removed `r` is unlocked,
  `|L r| > 2`, and went through `ms_solver_remove_clause` (no reason is
  erased); then the `check_garbage` post. Abstract: **refines `inv_reduce`**
  (`set learnt' ⊆ set learnt`) after L-PERM; W4 preserved because locked
  clauses are kept; W7 preserved (premises quantify over remaining clauses).
* Loops: validation (95-99) `∀k<i. lrn!k valid`, measure `n - i`; removal
  (102-111) as in `remove_satisfied`, with `locked` evaluated only for
  `|L| > 2` (105), measure `n - i`. The `clause` pointer (103) stays valid
  across `ms_solver_locked`/`ms_solver_remove_clause` (no table growth).
* Callees `ms_solver_check_garbage`, `ms_arena_get_const`, `reduction_sort`,
  `ms_solver_locked`, `ms_solver_remove_clause`, float unit.

**`ms_solver_simplify(p, out)`** (116-145). Pre `WF s p Σ`, `AINV F0 Σ`, `ok ⟶
qh = |M| ∧ wl_inv (qh Σ) Σ`, `✓s out` disjoint. Post:
* `failed ∨ dl ≠ 0`: FAIL.
* `¬ok`: `True, out⟦⟧ = False`, `t = s` otherwise.
* propagation conflict: `ok := False`, `out⟦⟧ = False`; `¬ satisfiable F0` by
  `unsat_sound_root_conflict` (the conflict clause is in `db`, all its
  literals false on the trail, which is the root). `AINV` holds with `¬ok`.
* `(simpDB_assigns ≥ 0 ∧ |M| = simpDB_assigns) ∨ simpDB_props > 0`: `True,
  out⟦⟧ = True`, state = propagate post.
* otherwise: `remove_satisfied(learnts)`, `remove_satisfied(clauses)` if the
  `remove_satisfied` setting is on, `check_garbage`, `rebuild_order_heap`,
  overflow checks (137-140, FAIL), `simpDB_assigns := |M|`, `simpDB_props :=
  clauses_literals + learnts_literals`, `out⟦⟧ = True`.
* `out = True`: `API`-like state at level 0 with `ok`, `qh = |M|`, W7,
  `solver_inv F0 (α Σ')` (by `inv_root_enqueue`, `inv_reduce`,
  `inv_remove_satisfied`, GC = identity on `α`).
* Callees `ms_solver_propagate`, `ms_solver_remove_satisfied`,
  `ms_solver_check_garbage`, `ms_solver_rebuild_order_heap`.

#### 3.5.5 Input (`minisat_input.c`)

**`literal_selection_sort(a, n)`** (static, 4-12): pre `n` valid int cells.
Post: cells sorted ascending, `mset` preserved. Loops: outer `sorted (take i
a) ∧ (∀k<i. ∀l∈[i,n). a!k ≤ a!l) ∧ mset preserved`, measure `n - i`; inner
`best ∈ [i, j) ∧ a!best = Min (a[i..j))`, measure `n - j`.

**`literal_sort(a, n)`** (static, recursive, 18-46): post `True ⟹ sorted ∧ mset
preserved`; `False ⟹ mset preserved` (unreachable for `int` comparison:
`<` is a strict total order, so the Hoare partition never runs off either end
— proving this removes a spurious-failure path but is not needed for Stage
A). Partition invariant (24-33) for sortedness: `∀k<i. a!k ≤ pivot`, `∀k>j.
pivot ≤ a!k` (after the do-while), `pivot` occurs in `a[0..n)`; after the
loop `∀k<i. a!k ≤ pivot ≤ a!l` for `l ≥ i`. Measures as in `reduction_sort`.

**`ms_solver_add_clause(p, lits, acc)`** (48-86).

Pre: `API s p Σ F0`, `vec_rep s lits ls` where `lits` is either `p→add_tmp`
(the API wrappers, `minisat_api.c:85,90`) or a caller vector disjoint from
`sfp`; `✓s acc` disjoint. Let `C = map lit_of ls` (the clause added to `F0`).

Post:
* `failed ∨ dl ≠ 0`: FAIL.
* `¬ok`: `True`, `acc⟦⟧ = False`, `t = s` otherwise; `AINV (F0 @ [C]) Σ`
  (`¬ satisfiable F0 ⟹ ¬ satisfiable (F0 @ [C])`).
* some `l < 0 ∨ lit_var l ≥ nv`: FAIL (C++ would assert/UB).
* sort failure: FAIL (unreachable).
* define `norm` = the functional reading of 56-68 on the sorted list `Cs`:
  `Sat` if some literal is true at the root or equals the complement of the
  previously kept literal; otherwise `Kept K` with `K` the strictly increasing
  list of non-false literals with duplicates removed. Lemma: `Sat ⟹ ∀σ.
  extends σ (root (α Σ)) ⟶ clause_true σ C`; `Kept K ⟹ ∀σ. extends σ (root
  (α Σ)) ⟶ (clause_true σ C ⟷ clause_true σ K)`, `distinct (map lit_var
  K)`, every literal of `K` unassigned.
  * `Sat`: `True, acc⟦⟧ = True`, solver unchanged; `lits` holds some
    permutation/overwrite of `ls` with the same size (the early return at 63-64
    skips `literals->size = j`). Abstract: `inv_add_clause` with `C' = []`.
  * `Kept []`: `ok := False`, `acc⟦⟧ = False`, `lits' = []`; `¬ satisfiable
    (F0 @ [C])`.
  * `Kept [l]`: `unchecked_enqueue l UNDEF` at level 0, then `propagate`;
    `ok := (no conflict)`, `acc⟦⟧ = ok`. Abstract: L-UNIT, then root enqueues
    (L-ROOT); on conflict `unsat_sound_root_conflict`. Failure: FAIL.
  * `Kept K, |K| ≥ 2`: `ms_arena_alloc(K, learnt=False)`, push to `cls`,
    attach; `acc⟦⟧ = True`; abstract **`inv_add_clause`** with `C' = [K]`;
    W5 (`distinct` vars, `|K| ≥ 2`), W6 (attach), W7 (both watched literals
    unassigned, so no premise) hold. Allocation/push/attach failure: FAIL.
  * In all normal outcomes: `API s' p Σ' (F0 @ [C])`.
* Loops: range check (52-54) `∀k<i. valid_lit nv (ls!k)`, measure `|ls| - i`;
  normalisation (58-68) `j ≤ i ∧ take j lits' = K_i ∧ previous = (if j = 0 then
  -2 else last K_i) ∧ ¬Sat on take i Cs` where `K_i` = kept list for `take i
  Cs`, measure `|ls| - i`.
* Callees `literal_sort`, `ms_solver_value`, `ms_solver_unchecked_enqueue`,
  `ms_solver_propagate`, `ms_arena_alloc`, `ms_cref_vec_push`,
  `ms_solver_attach_clause`.

### Layer 5/6 — search (`minisat_search.c`)

Status codes (108): `FAIL = 0, CONTINUE = 1, FALSE = 2, TRUE = 3, UNDEF = 4`.

#### 3.6.1 `search_finish(scratch, res, out)` (static, 100-105)

Frees the local `learned` block (`ms_vec_clear(…, true)`), `out⟦⟧ := res`,
`True`.

#### 3.6.2 `search_conflict(p, cr, learned)` (static, 114-151)

Pre: `CM Σ cr qc`, `solver_inv F0 (α Σ)`, `ASM Σ`, `0 <
learntsize_adjust_cnt`, `vec_rep s learned _` (stack local of `search`).
Post:
* `dl = 0` → `FALSE`, `t = s`; **UNSAT**: `cr ∈ db (α Σ)`, all literals false
  on `M = root (α Σ)` ⟹ `¬ satisfiable F0` (`unsat_sound_root_conflict`).
* `CONTINUE`: with `Lc`, `bj` from `analyze`:
  `cancel_until bj`; if `|Lc| ≥ 2`: new live learnt clause `r` (`lits =
  Lc`), `lrn := lrn @ [r]`, attached, activity bumped; enqueue `Lc!0` with
  reason `r` (or `UNDEF` when `|Lc| = 1`, then `bj = 0`); decays;
  `learntsize_adjust_cnt` decremented and possibly reset to `≥ 1` (the
  `≥ 1.0 ∧ to_int ok` test, 136, keeps it positive) with `max_learnts`
  updated; optional progress report.
  Result state: `SL Σ' F0 _` with `qh' = |M'| - 1 ≥ tlast` (the asserting
  literal is unpropagated) and `wl_inv qh'` (for the new clause: `Lc!1` is
  false at level `bj` and the witness `Lc!0` is true at level `bj`).
  Abstract: **`inv_backtrack`, then `inv_learn`** (`F0 ⊨c Lc` from L-G)
  **then `inv_push`** (`bj > 0`) or **`inv_root_enqueue`** (`bj = 0`; `F0 ⊨c
  [Lc!0]` because `F0 ⊨c Lc` and the other literals are root-false).
  `ASM`: kept levels untouched; the new literal has a reason or is at level 0.
* `FAIL` → the caller FAILs (any callee failure; `|Lc| < 2` with `|Lc| ≠ 1`
  is unreachable).
* `backjump` is an `MsIntSlot` (118, PLAN 6b).
* Callees `ms_solver_analyze`, `ms_solver_cancel_until`, `ms_arena_alloc`,
  `ms_cref_vec_push`, `ms_solver_attach_clause`, `ms_solver_clause_bump`,
  `ms_solver_unchecked_enqueue`, decays, `ms_solver_progress_estimate`,
  report, float unit.

#### 3.6.3 `search_decide(p)` (static, 156-186)

Pre: `SL Σ F0 cc`, `qh = |M|`, `wl_inv |M|` (propagation complete, no
conflict). Post:
* `TRUE`: `pick_branch_lit` returned UNDEF: every decision variable assigned,
  `dl ≥ |asm|` hence (`ASM`) `set (asm Σ) ⊆ set M`; `solver_wf ∧ ok ∧ qh =
  |M|`; with `DC`, L-SAT-ALL gives the `sat_sound_assumptions` premises.
* `FALSE`: either (a) `simplify` returned `out = False`: `ok' = False`,
  `¬ satisfiable F0`, `confl` unchanged; or (b) the assumption `a =
  asm!dl` is false: `analyze_final (¬a)` result `Cf` in `confl`, `F0 ⊨c Cf`,
  `∀l∈set Cf. lit_neg l ∈ set (asm Σ)`, `Cf ≠ []`.
* `CONTINUE`: new decision level(s) and a decision literal enqueued with
  reason `UNDEF` (an assumption `asm!dl` if `dl < |asm|`, else the branching
  literal); `SL Σ' F0 cc`, `qh = |M'| - 1 = tlast'`. Abstract: possibly
  `inv_remove_satisfied`/`inv_reduce`/root enqueues (simplify, reduce_db), then
  `inv_push` (the decision).
* `FAIL` otherwise.
* Assumption loop (167-177): `SL ∧ qh = |M| ∧ wl_inv |M| ∧ next = UNDEF ∧
  ASM` (the dummy level opened for a true assumption satisfies the second
  half of `ASM`), measure `|asm| - dl`.
* Callees `ms_solver_simplify`, `ms_solver_reduce_db`, `ms_solver_value`,
  `ms_solver_new_decision_level`, `ms_solver_analyze_final`,
  `ms_solver_pick_branch_lit`, `ms_solver_unchecked_enqueue`, float unit.

#### 3.6.4 `search_stop(p)` (static, 192-197)

Pre: `SL`, `qh = |M|`, `wl_inv |M|`. Post `UNDEF`: `progress_estimate`
stored (opaque), `cancel_until 0`: `tlim = []`, `solver_wf`, `ok`, W7,
`solver_inv` (`inv_backtrack`). `FAIL` on callee failure.

#### 3.6.5 `ms_solver_search(p, limit, out)` (199-228)

Pre: `API s p Σ F0` with `ok Σ`, `solver_inv F0 (α Σ)`, W7, `0 <
learntsize_adjust_cnt`, `✓s out` disjoint.
Post:
* `failed ∨ ¬ok ∨ learntsize_adjust_cnt ≤ 0`: FAIL.
* `True ∧ out⟦⟧ = TRUE`: state **not** cancelled: `solver_wf ∧ ok ∧ qh = |M| ∧
  W7 ∧ ∀v<nv. dec!v = 1 ⟶ assigned v ∧ set (asm Σ) ⊆ set M ∧ solver_inv F0
  (α Σ')`.
* `True ∧ out⟦⟧ = FALSE`: `(confl' = confl Σ ∧ ¬ satisfiable F0)` (root
  conflict in `search_conflict` — `ok` is still `True`, `solve` sets it — or
  `simplify` with `ok' = False`) `∨ (confl' = Cf ≠ [] ∧ F0 ⊨c Cf ∧ ∀l∈set Cf.
  lit_neg l ∈ set (asm Σ))`. Memory invariants (`solver_wf⁻W7`) hold;
  `solver_inv F0 (α Σ')` holds.
* `True ∧ out⟦⟧ = UNDEF`: `tlim = []`, `solver_wf`, `ok`, `qh = |M|`, W7,
  `solver_inv F0 (α Σ')`.
* All: `F0` unchanged, the local `learned` block freed (`search_finish` or
  226), so the table is as at entry modulo solver blocks.
* Failure: FAIL (propagate failure, `conflict_count = INT_MAX`, helper `FAIL`).
* Loop (207-225), state `(Σ, conflict_count, learned)`: `SL Σ F0
  conflict_count ∧ vec_rep learned _ ∧ learned block owned by the frame`.
  Measure (only if `limit ≥ 0`): lexicographic
  `(nat (limit - conflict_count), trail rank)` where the trail rank orders the
  level-size vector `[|level 0|, …, |level dl|]` lexicographically with
  "proper extension is larger" (a finite set: at most `nv + |asm| + 1`
  entries summing to `≤ nv`), used decreasingly. A conflict step with
  `conflict_count < limit` decreases the first component; a conflict step
  beyond the limit keeps it at 0 but increases the rank (the levels `< bj`
  are kept and level `bj` gains the asserting literal — needs analyze posts 2
  and 4); a decide step appends a level (rank increases) and is impossible
  once `conflict_count ≥ limit` (the stop test fires first); propagation only
  increases the last entry. This is a Stage-B obligation; Stage A may instead
  use the partial-correctness rule for this loop, as it must when `limit < 0`
  (only if `restart_first` is negative).
* The split into `search_conflict`/`search_stop`/`search_decide` (commits
  `89aa005`, `e5dc40c`) is behaviour-preserving: compared with the pre-split
  body (`8cee63b`) every `goto fail` became `SEARCH_FAIL`, every `return
  search_finish(…)` a status code, in the same order of tests.

#### 3.6.6 `ms_solver_solve(p, out)` (230-262)

Pre: `API s p Σ F0`, `✓s out` disjoint; configuration: `collect_hook = NULL`.
Post:
* `failed`: `False, t = s`.
* `confl := []`, `model := []` first.
* `¬ok`: `True, out⟦⟧ = FALSE` — UNSAT: `¬ satisfiable F0` from `AINV`.
* `learntsize_adjust_start_confl ≤ 0`, Luby/limit conversion failure,
  `restart = INT_MAX`, search/model-copy/cancel failure: FAIL.
* `True ∧ out⟦⟧ = TRUE`: `model' = ass` at the SAT point (length `nv`, values
  in `{0,1,2}`), and with **`DC Σ`** (every variable of every original clause
  is a decision variable — implied by "all variables decision"; see 3.2.7):
  for every `σ` with `∀v<nv. model'!v ≠ 2 ⟶ σ v = (model'!v = 0)`:
  `models σ F0 ∧ ∀a∈set (asm Σ). lit_true σ a` (L-MODEL, L-SAT-ALL,
  `sat_sound_assumptions`). Also `∀v<nv. dec!v = 1 ⟶ model'!v ≠ 2`.
* `True ∧ out⟦⟧ = FALSE`: `(confl' = [] ∧ ok' = False ∧ ¬ satisfiable F0) ∨
  (confl' ≠ [] ∧ ok' = True ∧ F0 ⊨c confl' ∧ ∀l∈set confl'. lit_neg l ∈ set
  (asm Σ))` — the latter gives `¬ sat_under F0 (asm Σ)`
  (`final_conflict_unsat_under`).
* `True ∧ out⟦⟧ = UNDEF`: no semantic claim (budget/interrupt).
* In all normal outcomes `API s' p Σ' F0` (`cancel_until 0` at 259).
* **Budget, interrupt and failure never produce TRUE/FALSE:** `UNDEF` comes
  only from `search_stop`; `within_budget` false after a TRUE/FALSE search
  result keeps that result (as in C++); failure returns `False` (error).
* Loop (243-254): `API`-state invariant `solver_wf ∧ tlim = [] ∧ ok ∧ qh = |M|
  ∧ W7 ∧ solver_inv F0 (α Σ) ∧ confl = [] ∧ 0 < learntsize_adjust_cnt ∧
  restart ≤ INT_MAX ∧ status = UNDEF` at the head; no measure (Stage B:
  completeness under no budget/interrupt and float assumptions).
* Callees `ms_solver_luby`, `search_power`, `ms_solver_search`,
  `ms_solver_within_budget`, `ms_vec_copy`, `ms_solver_cancel_until`, report.

#### 3.6.7 `ms_solver_solve_limited(p, A, out)` (264-269)

Pre: `API`, `vec_rep s A as` with `A = p→assumptions` or disjoint from `sfp`.
`failed`: `False, t = s`. Copy failure: FAIL. Else `asm := as` and the
`ms_solver_solve` post with `asm Σ = as`.

### 3.13 External prototypes (trusted contracts, outside the TU)

| Prototype | Contract (to be given via `declare_prototype`, not `no_body`) |
|---|---|
| `ms_realloc_T(q, n)`, `ms_free_T(q)` for `T ∈ {int, cref, real, watcher, watch_list, allocation}` | `realloc_rel`/`free_rel` of `Alloc_Spec.thy` at element type `T` (overflow-checked `n * sizeof(T)`; `n = 0` → NULL); `realloc_pre`/`free_pre` as guards. |
| float unit (`minisat_real.h`) | no heap/global writes (`MODIFIES:` empty); result: *some* value of the result type (`MsRealInt.ok`, `MsRealSize.ok` arbitrary bools). No soundness or safety proof may depend on a float result. |
| `ms_report_*` | no heap/global writes relevant to the solver (I/O only); return unit. |
| `ms_external_interrupt_hook(ctx)` | reads at most, writes nothing in the lifted state, returns some bool. `no_body` (`gets_the`, read-only) is an acceptable model for this one. |
| `ms_external_collect_hook(solver, ctx)` | **excluded** (W11 requires `collect_hook = NULL`); a SimpSolver verification must specify it. |

`no_body` is acceptable only for the read-only hook; for the allocator it is
not a model (PLAN item 5, `isabelle/alloc/README.md`).

---------------------------------------------------------------------------

## 4. Proof plan

### 4.1 Dependency DAG (callee → caller)

```
types ─┬─────────────────────────────────────────────────────────────┐
vec ───┼─ typed_vec ─┬─ heap ── assign(var_order, random, init, release,
       │             │            new_var, set_*, value, new_level,
       │             │            unchecked_enqueue, enqueue, cancel_until,
       │             │            var_bump/decay, pick_branch_lit)
       │             ├─ queue (leaf, simp only)
       └─ clause ─── arena ─┬─ bcp(watch_index/remove, clause_watches, attach,
                            │       detach, locked, satisfied, remove_clause,
                            │       clean_watch, clean_all) ─── propagate
                            │                                     │
          assign ───────────┴──── analyze(clause_bump/decay,      │
                                   lit_redundant, analyze,        │
                                   analyze_final)                 │
          arena + bcp ── gc(reloc_all, garbage_collect, check_garbage)
          bcp + gc + heap ── maintain(reduction_less/sort, remove_satisfied,
                                      rebuild_order_heap, reduce_db) ── simplify(+propagate)
          assign + bcp + propagate + arena ── input(literal_sort, add_clause)
          propagate + analyze + maintain + assign ── search_conflict / search_decide /
                                                     search_stop ── search ── solve ── solve_limited
```

### 4.2 Shared definitions to freeze first (one owner, before fan-out)

| Theory | Contents | Depends on |
|---|---|---|
| `Core_Program.thy` | `install_C_file "core_all.c" [ghostty = "alloc_table"]`, prototype bodies for the 12 allocator wrappers (copy of `Vec_Alloc.thy` pattern, generic `realloc_rel`), float/report/hook prototypes, one `autocorres` call (the survey's options; `no_heap_abs` for the wrappers) | `Alloc_Spec.thy` |
| `Rep_Base.thy` | notation of 0.2, `lframe` over **all** lifted heaps of the core program, `fresh_in`, `tvec_rep` for the four typed vectors + `vec_rep`, the lifted allocator bridge lemmas (`realloc_T_L_vcg`, `free_T_L_vcg`) per element type, `vec_rep_frame`-style lemmas for each | `Core_Program.thy` |
| `Arena_Rep.thy` | `cval`, `aslot`, `arena_abs`, `clause_rep`, `slot_rep`, `arena_rep`, `arena_wf`, `refs/idx/clause/live/cpt`, `csize`, `abstraction` | `Rep_Base.thy` |
| `Heap_Rep.thy` | `heap_rep`, `heap_fp` | `Rep_Base.thy` |
| `Solver_Rep.thy` | `watcher`, `wl_rep`, `cst`, `solver_rep`, `OWN`, `sfp`, `Dead`, `α`, `solver_wf` (W0–W11 as separate definitions `W0 … W11`), `wl_inv`, `AINV`, `API`, `SL`, `ASM`, `CM`, `DC`, `SFrame`, FAIL shape | the two above, `Solver_Invariants.thy` |
| `Solver_Invariants.thy` (extend) | L-PERM, L-UNIT composition, entailment-from-`G` lemma (L-G), `inv_learn` usage note | `CNF.thy` |
| `Implication_Graph.thy` | L-VAL, L-LOCK, L-ROOT, L-RES, L-MIN, L-FINAL, L-SAT, L-SAT-ALL, L-MODEL (pure lemmas over `cst`) | `Solver_Rep.thy` |

Once these statements are frozen, every contract in Section 3 can be stated
in Isabelle, and the work packages below proceed in parallel against callee
**statements** (callee specs may be `sorry`-free only at the end; until then
a WP uses the frozen callee statements as hypotheses, never as axioms in a
committed theory).

### 4.3 Work packages (disjoint theory files)

| WP | Theory file | Functions | Uses statements of | Size |
|---|---|---|---|---|
| WP0 | `Typed_Vec_Specs.thy` | `ms_vec_*` on the core TU (port `Vec_Alloc.thy`), `ms_vec_move`, all 14 typed-vector functions | Rep_Base | M |
| WP1 | `Types_Specs.thy` | 14 literal/lbool primitives | — | S |
| WP2 | `Heap_Specs.thy` | 13 heap functions (generic comparator hypothesis) | WP0 | M |
| WP3 | `Arena_Specs.thy` | `ms_clause_*` (5), `arena_index`, `arena_reserve_slot`, `ms_arena_*` (9) | WP0 | L (reloc, alloc) |
| WP4 | `Queue_Specs.thy` | 10 queue functions | WP0 | S, low priority (simp only) |
| WP5 | `Assign_Specs.thy` | 15 assign functions | WP0–WP3, Implication_Graph (L-VAL) | L |
| WP6 | `BCP_Specs.thy` | watch helpers, attach, detach, locked, satisfied, remove_clause, clean_watch, clean_all | WP3, WP5 | M |
| WP7 | `Propagate.thy` | `ms_solver_propagate` | WP5, WP6, L-ROOT | XL |
| WP8 | `Analyze.thy` | analysis helpers, clause_bump/decay, lit_redundant, analyze, analyze_final | WP3, WP5 (var_bump), L-RES, L-MIN, L-FINAL | XL |
| WP9 | `GC.thy` | reloc_all, garbage_collect, check_garbage | WP3, WP6 | L |
| WP10 | `Maintain.thy` | reduction_less/sort, remove_satisfied, rebuild_order_heap, reduce_db, simplify | WP2, WP6, WP7 (propagate stmt), WP9 | L |
| WP11 | `Input.thy` | literal sorts, add_clause | WP3, WP5, WP6, WP7 (stmt) | M |
| WP12 | `Search.thy` | budget/interrupt (6), luby, power, progress, search_finish, search_conflict, search_decide, search_stop, search | WP5, WP7, WP8, WP10 (stmts), L-SAT-ALL | L |
| WP13 | `Solve.thy` | solve, solve_limited, the three top-level theorems (SAT / UNSAT / UNSAT-under-assumptions) and the "no SAT/UNSAT from budget/error" theorem | WP12 | M |

Pure-math packages that can start immediately and in parallel:
`Implication_Graph.thy` lemmas (L-MIN and L-FINAL are the largest), and the
`Solver_Invariants.thy` additions.

### 4.4 Known hard parts

1. **`ms_solver_propagate`**: the inner-loop invariant with the in-place
   compaction (`take j E @ drop i E` as the logical list while the physical
   size is still `end`), the cached `entries`/`lists` pointers (valid because
   pushes go to other lists, `index ≠ p.x`, and the table is never
   reallocated), and `wl_inv'` with the pending suffix.
2. **`ms_solver_analyze`**: the resolution invariant AI with the four interacting
   loops, `seen` bookkeeping, and the minimisation argument L-MIN (needs the
   well-founded order on trail positions from W4); `lit_redundant` may mark the
   UIP's own variable (abstract-level bit collisions mod 32) — L-MIN covers it.
3. **`ms_solver_reloc_all` / `ms_arena_reloc`**: the partial relocation map
   stored in the source slots, two arenas simultaneously, `relocation_owner`
   pointer comparison with a stack address, and `cpt` pointer expiry in the
   target.
4. **Nested-field pointers into array elements**: `&lists[i].entries`
   (`minisat_bcp.c:47-55,204`, `minisat_assign.c:103,155`) and
   `&slots[j].clause.literals` (`minisat_arena.c:129`). `MsAllocation_C.clause_C`
   and `MsClause_C.literals_C` are in `addressable_fields`;
   `MsWatchList_C.entries_C` is **not** (only `MsWatchListVec_C.data_C`) —
   check in the survey's output how AutoCorres2 lifts `&lists[i].entries`
   before freezing `wl_rep`.
5. **Allocator typing of struct arrays**: `realloc` of the slot table and of the
   watch-list table moves records that contain owning pointers; the
   `realloc_rel` copy clause must be shown to preserve the nested `vec_rep`s
   (heap type descriptions of `MsAllocation_C`/`MsWatchList_C` include their
   sub-fields).
6. **Function pointers**: the heap comparator via `[[calls(solver_var_order)]]`
   with `context = p` (self-reference: the heap inside the solver points back to
   the solver), the interrupt hook, the collect hook.
7. **Recursion**: `reduction_sort` and `literal_sort` (AutoCorres2 recursion
   measure argument).
8. **Local arrays/structs on the stack**: `MsIntVec *vectors[5]` in `new_var`
   (`minisat_assign.c:135`), `MsArena target` (`minisat_gc.c:49`), `MsIntVec
   learned` (`minisat_search.c:203`), `MsIntVec variables`
   (`minisat_maintain.c:69`), `MsIntVec new_heap/new_indices`
   (`minisat_heap.c:133`), `MsIntSlot` holders.

### 4.5 Risky spots in the C code (with the contract consequence)

1. **Places where the C differs from MiniSat C++** (all behaviour-preserving on
   reachable states, or turning C++ UB into an error):
   * the arena (slot table + per-clause blocks + logical word-offset CRefs,
     `minisat_arena.c`) instead of the packed region allocator;
   * `ms_arena_reloc` reuses a recorded relocation only if the owner is the
     same target (`:121-127`);
   * every range test that returns `solver_fail` (listed per contract);
   * `ms_heap_build` uses temporaries instead of in-place rebuild
     (`minisat_heap.c:133-147`);
   * `literal_sort`/`reduction_sort` recurse on the smaller part and check scan
     bounds (`minisat_input.c:18-46`, `minisat_maintain.c:15-47`);
   * `reduce_db` returns early for an empty learnt list, skipping the float
     division by zero (`minisat_maintain.c:92`);
   * `solve` fails if `learntsize_adjust_start_confl ≤ 0`
     (`minisat_search.c:238`), and `search` if `learntsize_adjust_cnt ≤ 0`
     (`:201`); C++ would run with a never-firing adjustment (Finding D1);
   * float→int conversions are checked (`to_int`, `to_size`) and fail instead
     of UB (`minisat_search.c:135-141,248-249`, `minisat_assign.c:23-30,295-296`);
   * `conflict_count == INT_MAX` and `restart == INT_MAX` fail
     (`minisat_search.c:213,252`); the `num_props`/`simpDB_props` guard
     (`minisat_bcp.c:221-222`) and the `simpDB_props` computation guards
     (`minisat_maintain.c:137-140`).
2. **Integer-overflow guards** the contracts rely on: `ms_mk_lit` (`types.c:9`);
   `new_var` `n < (INT_MAX-1)/2` (`assign.c:133`, so `2(n+1)` and every literal fit
   in `int`); vector `INT_MAX - 1` capacity/size caps; arena `words + w ≤
   UINT32_MAX` (`arena.c:55`, so every CRef `< UNDEF`); heap `size < INT_MAX-1`
   (`heap.c:77-78`, so `i*2+1` and `(int)i` are safe); `learntsize_adjust_cnt >
   0` before `--` (`search.c:132`, guarded by 136 and 201); `budget_at`
   decoding (`search.c:7-11`).
3. **`int` vs `size_t` casts** (each discharged by an invariant):
   `(int)trail.size` (`assign.c:207`, W0/W1: `|M| ≤ nv`), `(int)trail_lim.size`
   as a level (`assign.c:222`, W0 `dl ≤ INT_MAX - 1`), `(size_t)trail_lim.data[k]`
   (`assign.c:243-244`, `analyze.c:210`, W2 non-negative), `(size_t)levels[v] >=
   trail_lim.size` (`analyze.c:110`, guarded by `levels > 0`), `(int)n`
   (`assign.c:168,170`), `(int)a` into `dirties` (`bcp.c:76,80`, `a < 2·nv`),
   `(int)i` heap indices (`heap.c:25,29,49,53,83,144`), `(size_t)(literal/2)`
   after `literal ≥ 0` tests, `(uint64_t)conflict_budget` only when `≥ 0`
   (`search.c:16-17`), `(int64_t)num_props` after `≤ INT64_MAX`
   (`bcp.c:221-224`), `(size_t)simpDB_assigns` only when `≥ 0`
   (`maintain.c:127`), `(int)trail.size` for `simpDB_assigns` after `≤ INT_MAX`
   (`maintain.c:137,141`). Report-only conversions of unsigned values to `int`
   (`search.c:145-147`, `gc.c:58`) are implementation-defined, not undefined:
   **confirm the C parser emits no guard for unsigned→signed narrowing**
   (otherwise these become proof obligations that fail for huge counters).
   `ms_lit_var` is an arithmetic right shift on a signed value; every core call
   site validates `x ≥ 0` first (`assign.c:197-200`, `bcp.c:95-96,122`) —
   **confirm whether the C parser guards `>>` on negative signed operands**.
4. **Holder structs for AutoCorres2**: `MsIntSlot { int value; }`
   (`minisat_internal.h:24`) is used for `next` in `pick_branch_lit`
   (`assign.c:288`) and `backjump` in `search_conflict` (`search.c:118`);
   `analysis_var` returns the variable instead of writing an `int` out-cell
   (`analyze.c:8-15`). `MsVarSlot` (commit `a204588`) no longer exists; it
   was replaced by `MsIntSlot` (`89aa005`). Contracts treat `slot→value` as the
   original `int` local; `MsIntSlot_C.value_C` must stay in
   `addressable_fields`.
5. **The `search_conflict` / `search_decide` / `search_stop` split** (PLAN item
   6d): the loop dispatches on a status code; `learned` is owned by `search`
   and freed on every exit; `search_conflict` returns `FALSE` for a level-0
   conflict *after* `++conflicts` and `++conflict_count` (same order as C++).
6. **Failure without `failed`**: `ms_solver_value`, `ms_solver_luby`,
   `ms_solver_var_decay`/`clause_decay` on a failed solver, every arena/vector
   function, and `ms_solver_enqueue` on a false literal return `False`
   without setting `failed`. Each core caller converts to FAIL; contracts above
   say which.
7. **Pointers that expire**: `ms_arena_get` results across any allocation in the
   same arena (checked: `search_conflict` re-fetches after `ms_arena_alloc` via
   `attach`; `ms_arena_reloc` fetches the copy after allocating; propagate,
   analyze, reduce_db and remove_satisfied never allocate in the arena while
   holding a clause pointer). The cached `refs = roots->data` in
   `remove_satisfied`/`reduce_db`/`reloc_all` stays valid because those loops
   never resize the root vectors.

---------------------------------------------------------------------------

## 5. Findings

No behaviour of the core C port was found that breaks memory safety or
SAT/UNSAT soundness on states satisfying the invariants above; each C
function was compared with `core/Solver.cc` (MiniSat 2.2 code:
`addClause_`, `attachClause`, `detachClause`, `removeClause`, `propagate`,
`analyze`, `litRedundant`, `analyzeFinal`, `cancelUntil`, `pickBranchLit`,
`search`, `solve_`, `reduceDB`, `removeSatisfied`, `simplify`, `relocAll`,
`garbageCollect`). The pre-split `ms_solver_search` (`8cee63b`) was diffed
against the current helpers. The findings below are (A) gaps in the
already-proved abstract layer that would block the proofs as stated, and (D)
C-level deviations or latent hazards that the contracts must reflect.

### A — abstract layer (`Solver_Invariants.thy`)

> **Status (05d3c82):** A1–A3 are resolved in `Solver_Invariants.thy`:
> A1 by `base`, `inv_entails_from_base`, `inv_learn_base`, `unsat_sound_base`,
> `unsat_sound_assumptions_base`; A2 by `solver_inv_cong` (clause sets
> compared as sets of literal sets; learned clauses may be weakened); A3 by
> `inv_add_unit` and `ainv` (`ainv_not_ok_add`, `ainv_set_not_ok`, `ainv_ok`).
> A4 stays a hypothesis (`DC`) of the concrete SAT theorem.
> Concrete forms (Implication_Graph.thy): A1 via `L_G` with `G cs = base (α cs)`;
> A4 is the hypothesis `DC cs` of `L_SAT_ALL` and `sat_sound_concrete`.

**A1 (blocks the analyze/analyze_final proofs as stated).**
`inv_learn_from_db` and `unsat_sound_assumptions` require the derivation base
`G ⊆ db S`. MiniSat's analysis drops level-0 literals
(`minisat_analyze.c:69,107,163,227`: `levels > 0`) and unit clauses are never
stored (`minisat_input.c:72-77`, `minisat_search.c:122-129`), so the learned
clause is in general entailed only by `db S` **plus the root units**.
Scenario: add `(¬a ∨ c ∨ d)`, `(¬a ∨ c ∨ ¬d)` (stored with 3 literals), then
the unit `a` (enqueued at the root, not stored). A conflict on `d` at level 1
after deciding `¬c` resolves the two clauses to `(¬a ∨ c)` and drops the
root-false `¬a`, learning `[c]`. `db S = {(¬a∨c∨d), (¬a∨c∨¬d)}` does not
entail `c` (take `a = c = false`), so no `G ⊆ db S` exists; but `F0 ⊨ c`.
Fix (statement level, no C change): use `inv_learn` with `F0 ⊨c C` derived
from `G Σ = db @ map (λl.[l]) root` (L-G), and state an UNSAT-under-assumptions
theorem with `F0 ⊨c C` directly (`final_conflict_unsat_under`). Also, the
premise `∀D ∈ set G. G ⊨c D` of `inv_learn_from_db` is trivially true and can
be dropped.

**A2.** `propagate` permutes literals inside stored clauses
(`minisat_bcp.c:181,197-198`) and `reduce_db` permutes `learnts`; `α` (lists
of lists) changes although the clause sets do not. `solver_inv` is invariant
under such permutations (L-PERM) but no lemma states it yet.

**A3.** Unit input clauses are never stored: the add-unit step is not one of
the listed transitions; it is the composition L-UNIT. Similarly `ok` is not in
`astate`; `AINV` (2.2) is needed because `solver_inv (F0 @ [C])` is not
preserved when `add_clause` is called on a solver with `ok = false`.

**A4.** `sat_sound` needs `∀C ∈ orig. ∃l ∈ C. l ∈ trl`. This holds at a SAT
answer only under the configuration condition `DC` (every variable of every
original clause is a decision variable): `ms_solver_set_decision_var(v,
false)` or `ms_solver_new_var(…, eligible = false, …)` can make `solve`
return TRUE with clauses not satisfied by the trail (a clause over unassigned
non-decision variables). This is source behaviour (C++ comment on SAT
totality, `minisat_solver.h:176-177`); the top-level SAT theorem must carry
`DC` as a hypothesis.

### D — C-level deviations and latent hazards

**D1 (deviation, error-only).** `ms_solver_solve` fails (`solver_fail`) when
`learntsize_adjust_start_confl ≤ 0` (`minisat_search.c:238`) and
`ms_solver_search` when `learntsize_adjust_cnt ≤ 0` (`:201`). C++ runs in
that configuration (with `learntsize_adjust_cnt = 0`, `--cnt == 0` never fires,
so the learnt-size schedule never adjusts). Not a soundness issue (an error
result, never SAT/UNSAT), but an observable difference for that option value.

**D2 (deviation, error-only).** Opaque-float range checks turn C++ UB into
`solver_fail`: random seed domain and random result (`minisat_assign.c:18-30`),
random heap index (`:295-296`), learnt-size schedule (`minisat_search.c:136,
141`), restart limit (`:248-249`). Under the opaque float spec all of these
failure paths are *reachable in the proof* (Stage A proves them as error
results; Stage B needs float assumptions to exclude them).

**D3 (deviation, error-only).** `reduction_sort` returns `False` (→
`solver_fail` in `reduce_db`, `minisat_maintain.c:100`) when the comparator is
inconsistent, where C++ `sort` would read out of bounds. With NaN or otherwise
non-transitive float activities the C solver stops with an error instead of
UB. Stage A: error; Stage B: needs a float assumption.

**D4 (latent hazard, not reachable from core code).** Reasons of unassigned
variables are stale (`cancel_until` does not reset them, as in C++), and
garbage collection relocates only reasons of trail variables
(`minisat_gc.c:16-33`). After a collection a stale `reasons[v]` is an old-arena
word offset that may coincide with a **different live clause** of the new
arena. Every current reader checks assignment first (`ms_solver_locked`
requires `value(c[0]) == TRUE`, `minisat_bcp.c:97`; analysis reads reasons only
of assigned, level>0 variables), so this is safe; it is memory-safe in any
case (all lookups go through `arena_index`), but any new code reading
`reasons[v]` for an unassigned `v` would silently get a wrong clause. W4
deliberately says nothing about unassigned variables.

**D5 (latent hazard, guarded by the invariant).** In `ms_solver_reloc_all`, a
trail reason that is neither relocated nor locked is left unrelocated
(`minisat_gc.c:25-31`, as C++); after `ms_arena_move` it would refer into the
new arena by an old offset (same effect as D4). Under W4 every trail reason is
locked, so the branch is dead; the GC contract requires W4 as a precondition.

**D6 (contract subtlety).** `ms_solver_remove_clause` on a locked clause
erases the reason (`minisat_bcp.c:121-122`). If that happened at decision level
> 0 the literal would become a reason-less non-decision literal, breaking the
assumption-tracking property used by `analyze_final` (decisions at assumption
levels are assumptions) and the first-UIP argument. In the core this happens
only in `remove_satisfied`, called only from `simplify` at level 0
(`minisat_maintain.c:118,133-134`); `reduce_db` removes only unlocked clauses
(`:105-107`). The contract of `remove_clause` therefore carries
`locked r ⟹ level 0`.

**D7 (contract subtlety).** `ms_solver_add_clause` on the satisfied/tautology
path returns before `literals->size = j` (`minisat_input.c:62-64`): the caller's
vector keeps its size but its contents are sorted and partly overwritten.
Harmless for the API (`add_tmp` is scratch), but the contract must not claim
the input vector is unchanged.

**D8 (verification hazard).** `MsWatchList_C.entries_C` is not in the
survey's `addressable_fields` although `&lists[i].entries` is passed to typed
vector functions (`minisat_bcp.c:47-55,204`, `minisat_assign.c:103,155`); the
survey succeeded, but the lifted form of these field pointers must be checked
before `wl_rep` is frozen (4.4 item 4).

**D9 (verification hazard).** `solver_var_order` indexes `activity` without a
bounds check (`minisat_assign.c:8-9`); its safety rests entirely on heap keys
being `< nv` (W8/`heap_rep`) and on `context == p` (W11). Any API that let a
caller install another comparator or context, or move the solver struct after
`ms_solver_init`, would break memory safety (the header requires a stable
address, `minisat_solver.h:3`).

### E — corrections found while proving (Assign_Steps.thy, 2026-11-22)

**E1 (W0 too strict; frozen definition, fix pending).** `ms_solver_new_var`
fails only when `n ≥ (INT_MAX-1)/2`. At `n = 1073741822` it therefore succeeds
and gives `nv = 1073741823`, which violates W0's `nv < (ms_int_max-1) div 2`;
the claim "solver_wf Σ′" in 3.2.5 is false there. `new_var_wf` currently
assumes `Suc (nv cs) < (ms_int_max-1) div 2`. Planned fix: weaken W0 to `≤`
(`2·nv` still fits in an `int`), then drop the extra hypothesis. This waits
for a moment when no agent depends on the loaded Solver_State.

**E2.** `ms_solver_new_decision_level` also needs `dl < ms_int_max - 1` (from
the successful push) for W0, besides `qh = |M|`.

**E3.** ASM does not hold between the two halves of a decision: after
`new_level`, the new level may be an assumption level whose literal is not yet
enqueued. It holds again after the enqueue, so it is proved for the pair
(`decide_ASM`).

**E4.** `pick_branch_lit` does not preserve W8 for the returned variable
(removed from the heap but still unassigned). Only the composition
pick → new_level → enqueue preserves `solver_wf` (`decide_pick_wf`). A `None`
result preserves `solver_wf` and gives "all decision variables assigned"
(`pick_none_all_assigned`).

**E5.** `set_decision_var(v, false)` preserves DC only if `v` occurs in no
original clause (finding A4, now a hypothesis of `set_dec_DC`).

### F — corrections found while proving (Analyze_Steps / BCP_Steps, 2026-11-22)

**F1.** `cancel_ASM` needs only W2, not full `solver_wf` (conflict mode lacks
W7): `cancel_ASM_W2`.

**F2.** The AI of §3.4.6 must also carry `confl ≠ UNDEF` and `0 < path_count`
when `p ≠ UNDEF`. Both hold; the proof uses W4's decision clause and the
level-boundary ordering. They are part of `ana_inv`.

**F3.** The §3.4.6 precondition needs a literal of the conflict clause at level
`dl`. Conflict mode supplies it (`tlast ≤ qc`; `ana_pre_CM`).

**F4.** analyze_final's invariant needs `rootlen ≤ i`. The final clear needs
`seen_set ⊆ {var a}` at exit (other marked variables have positive level).

**F5.** `attach` cannot require W7 for the attached clause: search_conflict
attaches the learnt clause before enqueueing its asserting literal. Instead,
attach leaves W7 unchanged (`attach_W7`).

**F6.** The propagate "move" case needs "first literal not true". C control
flow guarantees it, and the proof uses it to show the clause is not a reason.

### G — corrections found while proving (Maintain_Steps / Search_Steps, 2026-11-22)

**G1.** `ms_solver_reloc_all` never clears reasons. Under W4, every
non-UNDEF trail reason is locked (`trail_reason_locked`), so all of them are
relocated. Reasons of unassigned variables keep stale old-arena values (D4/D5);
§3.5.3 already says this.

**G2.** remove_satisfied needs only `dl = 0` for solver_wf and α (not `ok`
or `qh = |M|`). reduce_db needs only solver_wf and the permutation for
solver_wf, and also solver_wf (W5 disjointness) for α.

**G3.** The GC copy sets `c_absw := 0`. This is harmless, since
`c_xtra = c_learnt` after GC.

**G4.** rebuild_order_heap needs `|IX| = |hix|` (W8 needs `|hix| = nv`); the
C proof of `ms_heap_build` must supply it.

**G5.** SL (§2.3) drops `0 < learntsize_adjust_cnt` and the `cc ≤ INT_MAX`
bound. They only matter for overflow and stay at the C level. SL adds
`asm = A` and `confl = []`, which tell apart the two FALSE results in solve.

**G6.** At the level-0 conflict exit only `solver_wf_m7` holds (W7 fails at
`qc`). Full solver_wf comes back once solve sets `ok := False`, because W7 is
then vacuous.

**G7.** Enqueue keeps ASM with only W0 and W1 (`srch_enq_ASM`). Propagate's
enqueue needs only W0, W1, W2 and W5 for PF.
