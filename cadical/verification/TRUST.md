# CaDiCaL verification boundary

This snapshot vendors CaDiCaL 3.1.0 from upstream commit
`e4d9bd93af444c6575a908a24da2c4130cb2a1c7` with local changes for BRiCk
extraction and the optional verified kernel. The master specifications in
[`TopLevelTheorem.v`](theories/TopLevelTheorem.v) refer to methods in the two
`cpp2v`-generated C++17 solver ASTs.
[`StockQueueSearchProof.v`](theories/cadical/StockQueueSearchProof.v) uses a
third release AST for the earlier extracted queue-search helper.
[`StockQueueCursorProof.v`](theories/cadical/StockQueueCursorProof.v) checks
the cursor and timestamp invariants used by that walk.
[`StockQueueBumpProof.v`](theories/cadical/StockQueueBumpProof.v) composes
the two queue mutation methods checked against the core AST. Its contract
requires valid link indices.
[`StockQueueCallerProof.v`](theories/cadical/StockQueueCallerProof.v) uses
the declarations selected from the release `analyze.cpp` and `decide.cpp`
ASTs. The generator keeps the selected compiler terms and their shared
names and types intact. Rocq checks the queue layouts and method bodies against the
earlier ASTs. The complete conflict-bump proof covers the literal index,
the tail return, the link move, the timestamp write through the libc++
subscript, and the conditional cursor update. It requires a representable
literal other than the minimum signed integer and valid link storage.
The non-tail branch also requires a live timestamp slot, a clock below
the signed maximum, and initialized assignment storage for the indexed
variable. The solver-wide proof that callers establish these conditions
remains open.
The stock `val` and `link` accessor proofs use the same release AST.
They require a live assignment byte at the signed offset from `vals`
and a live link cell at the absolute literal index, respectively.
The link accessor also requires a signed literal whose absolute value
fits in an `int`.
Rocq checks the complete stock selector from `decide.cpp`, including
cursor initialization, traversal, the conditional statistics and cursor
updates, and return cleanup. The two translation units agree on the
accessor bodies and layouts the selector uses. The contract requires a
finite predecessor path, assignment indices in the range of an `int`,
and room to add the skip count to the signed statistics counter. The
cursor-update branch requires an initialized timestamp for the chosen
variable. The caller must establish these conditions.
[`StockScoreHeapProof.v`](theories/cadical/StockScoreHeapProof.v) uses
the same `decide.cpp` extraction to check `use_scores` and the score
selector's root read and assignment test. The contract requires a live
root cell in the heap vector, a root index representable by an `int`,
and a live assignment byte at that index. The vector-size contract
requires typed endpoints with a distance representable by the SDK's
signed pointer-difference type. The `heap::index` proof covers existing
position slots and preserves the vector header. The `vector::back()`
proof assumes a live last slot immediately before the end pointer.
The proof covers the in-range access branch. Growth and score updates
remain outside this proof.
[`StockScoreExchangeProof.v`](theories/cadical/StockScoreExchangeProof.v)
checks the stock exchange method for distinct heap entries with live
array and position slots. It uses the extracted libc++ `std::swap`
body and BRiCk's existing `move` builtin semantics. The call contract
requires typed references to both SDK function symbols. The whole-vector
proof assumes the heap array and position map agree before the exchange
and proves that this relationship holds afterward.
[`StockScoreShrinkProof.v`](theories/cadical/StockScoreShrinkProof.v)
checks the pinned libc++ `vector::pop_back()` for one element through
the allocator call and both annotation wrappers. Its contract requires
a live last element, valid vector extent and capacity fields, a
positive unsigned element size, and typed references to the allocator
and SDK function symbols. The annotation proof covers the pinned
non-sanitized release configuration.
[`StockScoreRemovalProof.v`](theories/cadical/StockScoreRemovalProof.v)
checks the native pop and its sift-down loop for nonempty heaps. The table-level
contracts assume the array and position map agree before removal and
preserve that relation. They assume the unsigned sentinel is initialized
at its global address. The child method contracts assume a live
position slot and valid vector storage. The element-read contract
requires a successful child bound and a heap size that fits in
unsigned. The loop assumes every live entry has a score in the backing
table. Its checked result preserves the inverse relation and heap
membership across repair exchanges.
[`StockScoreOrderProof.v`](theories/cadical/StockScoreOrderProof.v)
checks the comparator against the pinned `Internal::stab` layout and
the libc++ double-vector subscript. The comparison uses BRiCk's
floating-point semantics for the extracted operations.
[`StockScoreSelectorProof.v`](theories/cadical/StockScoreSelectorProof.v)
checks the complete stable-mode selector, including repeated calls to
the native pop. It assumes each live heap entry has an assignment
byte, at least one entry is unassigned, and the comparator points to
the same `Internal` object. The contract requires the starting heap's
array and position map to agree, and each live entry to have a score.
[`StockDecisionDispatchProof.v`](theories/cadical/StockDecisionDispatchProof.v)
checks the native dispatcher with method contracts for its callees.
It establishes the behavior of the call to `use_scores()` from the
stock option and mode fields. The checked random method prefix owns
the option fields and the signed 64-bit conflict count and limit.
It preserves those fields, returns zero on rejection, and passes
control to the extracted suffix starting at `satisfied()` on acceptance.
The `satisfied()` gate uses a contract for the exact method in `decide.cpp`.
Rocq checks the full method under its release configuration. The contract
requires nonnegative depth and variable counts, an assigned-plus-unused
sum that fits the extracted unsigned type, and valid extents for the
assumptions, constraint, and trail. The signed vector size contract
assumes compatible begin and end pointers and a count that fits in
`ptrdiff_t`.
[`StockRandomSequenceProof.v`](theories/cadical/StockRandomSequenceProof.v)
checks the scheduling branch and the start method prefix in the pinned
`decide.cpp` AST. The depth test requires the assumption count plus the
constraint indicator to fit in signed `int`. The phase counter is signed
64-bit, and its increment requires a nonnegative input below its maximum.
[`StockRandomScheduleMathProof.v`](theories/cadical/StockRandomScheduleMathProof.v)
composes the enabled start method through both native libc++ wrappers
and the two schedule stores. Its truncation contracts require
representable results. The method theorem requires a
`stock_builtin_log_result` premise for each converted input. These are
obligations for BRiCk's `wp_builtin` semantics of `__builtin_log`.
[`StockRandomGeneratorProof.v`](theories/cadical/StockRandomGeneratorProof.v)
checks the unsigned RNG operations against the pinned `random.hpp`
implementations and the generator setup in `decide.cpp`. The setup
contract requires the initialized `internal` self-pointer, live seed and
statistics fields, and room for the signed decision counter increment.
BRiCk supplies the constructor with fresh stack storage. The AST and
the proof also cover the compiler-provided destructor on return.
The index contract requires a positive `max_var` representable as a
signed `int`.
[`StockRandomCandidateProof.v`](theories/cadical/StockRandomCandidateProof.v)
checks the native candidate loop with a complete live assignment array,
live 32-bit flags words at unassigned indices, and at least one
unassigned, non-unused variable. Rocq derives the successful draw trace
from the native generator's full period modulo 2^64. This result uses
the release AST, where the generator's nonzero assertion is erased.
The flags proof uses the existing libc++ vector subscript and the exact
`Flags::status()` and `Flags::unused()` methods. It requires the read-only
`STATUS_SHIFT` and `MASK3` global cells initialized to 25 and 7, as
specified in the generated translation unit. The solver call site's
establishment of the table and eligibility premises remains open.
[`StockRandomDecisionProof.v`](theories/cadical/StockRandomDecisionProof.v)
combines the gates, scheduler, and candidate loop for the complete
release method. The table and eligibility premises apply when selection
runs. The builtin result and representability premises apply when the
method starts a new sequence. The release dispatch theorem checks the
calls to the random selector, the `use_scores()` test, and both fallback
selectors on prepared solver state. It requires the native heap
invariants or a valid VMTF predecessor path when the corresponding
fallback runs. Establishing those premises at `Internal::decide()`
remains open.
[`StockPhaseChoiceProof.v`](theories/cadical/StockPhaseChoiceProof.v)
checks the complete release phase method in the pinned AST, including
the fallback guards and scope cleanup. The contract requires live
signed-byte cells at the selected index, input phases in `[-1, 1]`,
a nonnegative signed rephase counter, and a nonnegative index
representable as `int`.
[`StockDecideCallProof.v`](theories/cadical/StockDecideCallProof.v)
checks the pinned release `if (!decision)` guard and its three-statement
selection block. The block contract composes the native variable selector
with the target-option expression, the native phase call, and the write
to the local decision literal. It includes both C++17 argument evaluation
orders and local cleanup. The surrounding solver still needs to establish
the selector's state at this call site and supply live phase cells for
the returned index. The assumption and constraint branches remain outside
this contract.
[`StockTrailDecisionProof.v`](theories/cadical/StockTrailDecisionProof.v)
checks the handoff from the ordinary decision branch to the native trail
assignment call. The `search_assume_decision` method theorem threads
state through the exact release call sequence. Its specialization for
disabled external propagation checks the `internal->require_mode(SEARCH)`
call with a live self-pointer field and checks the notification against
`external.cpp`. The release `require_mode` discards its argument under
`-DNDEBUG`. The specialization links the exact `search_assign` call,
including both argument evaluation orders, the live global decision
reason, and cleanup of the by-value parameters. Within `search_assign`,
it checks the level-dependent mode call and preserves the level field.
The spare-capacity and full-capacity handoffs discharge the level-opening
premise with the corresponding native append proofs. A further theorem
checks the next two assignment declarations. It links the native
`vidx(lit)` call across translation units and evaluates the comparison
with the live external-reason field in both operand orders. The proof
requires a representable absolute value and a pointer-comparison
resource for the two reasons. The next theorem checks the native
`Var &v = var(idx)` declaration through the pinned libc++ subscript.
It assumes the index lies within the vector's initialized extent and a
live variable record at that slot. It preserves the vector endpoints and
the record, and passes the local reference and its scope cleanup to the
remaining assignment statements. For a non-null decision reason at a
positive level, the proof initializes `lit_level` from the solver level,
clears the local reason, and stores the level through the `Var` reference.
It covers both reason-comparison operand orders. The native
`get_trail_size()` reads the vector endpoints and converts the result
within the signed range. The assignment proof stores that position in
`Var::trail` and the cleared local reason in `Var::reason`, preserving
the trail vector. Starting with `num_assigned` equal to the trail
length, the proof checks the unsigned increment and the positive-level
short circuit that skips root-level unit learning. The next theorem
checks the native `sign(lit)` call, the signed-byte local, and
`set_val(idx, tmp)` with both argument evaluation orders. It assumes
live byte cells at the positive and negative indices and writes the
sign and its negation to them. The phase-saving proof checks the native
branch and the libc++ subscript at an in-bounds saved-phase index. It
writes the sign to that byte during normal search and preserves it
during lucky-phase search. The trail-append proof checks the native
`trail.push_back(lit)` call, its const-reference forwarding to
`emplace_back`, and the end-versus-capacity comparison in both operand
orders. It assumes comparable end and capacity pointers. The spare-capacity
proof follows the transaction constructor, the three-argument call to
allocator traits in all six permitted orders, the transaction position
increment, the destructor that commits the new vector end, and the
outer local cursor increment. It assumes a valid successor pointer,
nonnull 4-byte aligned raw storage, and a live source integer. The proof
uses BRiCk's forwarding rule for the pinned `std::forward` builtin and
checks the placement operator and initialization. It preserves the source
value and returns ownership of the initialized integer with its storage
provenance. The destructor compares the completed position with the
requested end and skips the recovery branch. The growth branch remains
a separate proof premise.
[`StockTrailConstructProof.v`](theories/cadical/StockTrailConstructProof.v)
[`StockTrailTransactionProof.v`](theories/cadical/StockTrailTransactionProof.v)

The spare-capacity theorem composes the construction proof with the store
to `__end_`, computation of `__end - 1`, return of the slot by
reference, and cleanup at the assignment call site. It uses the live
pointer and alignment of the spare slot and preserves ownership of the
capacity field. The annotation theorem checks the transaction's
`__annotate_increase(1)` call against the pinned non-sanitized SDK.
It evaluates the native vector bounds and computes the annotation
endpoints with `0 <= index < capacity <= INT64_MAX`. The release
annotation function discards the four pointer arguments and preserves
the vector state. [`StockTrailAnnotationProof.v`](theories/cadical/StockTrailAnnotationProof.v)

The integer trail growth proof checks the native full-vector request
`size() + 1` for `0 <= size < 2^62 - 1`. It checks the allocator-traits
method through the allocator's unsigned division by `sizeof(int)`.
The successful recommendation contract requires the requested size to
fit within that bound. Rocq checks the pinned `__recommend` body and its
call from the split-buffer initializer. It checks the native
`max_size()` implementation using the initialized global signed-limit
cell and the allocator bound, and it checks both native extremum
specializations, including the comparator lifetime and tie behavior.
For positive capacity, the integer allocator theorem assumes four-byte
integers with four-byte alignment, a false result from the runtime
constant-evaluation builtin, and successful ordinary allocation under the
typed builtin contract. Rocq checks the positive-capacity allocation
branch through the pointer and count stores and the allocation-result
destructor. The positive-capacity body theorem also uses valid pointers
at the start and capacity offsets, supplied by the allocation contract.
It checks the stores to all three split-buffer bounds. The full
positive-capacity constructor uses the BRiCk indirect-member initializer
patch described below. The call theorem checks the native declaration and
returns ownership of the initialized temporary to the rest of the slow
path. The next two statements require a non-null, aligned raw integer
slot and a valid successor pointer. Rocq checks placement construction
through the native allocator-traits call, including its six argument
evaluation orders, and checks the native post-increment of the split
buffer's end pointer. The relocation proof checks the native
destination calculation and the call into the relocation function.
Selection of the bulk-copy branch uses the false runtime
constant-evaluation result and the three initialized, true trait cells.
Rocq checks the destination, source, and byte count passed to
`__builtin_memcpy`. Its memory effect comes from the explicit builtin
contract. Under that contract, the publication theorem checks the
native pointer assignments and all three `std::swap<int*>` calls. It
returns the new bounds in the vector and the old allocation with an
empty element range in the split buffer. The full method checks both
annotation calls through the pinned release annotation function. The
slow-append tail checks the call, returns the exact new end pointer, and
destroys the temporary holding the old allocation. Rocq checks the
empty-range guard, the allocation base supplied to ordinary delete on
non-null storage, and destruction of the split-buffer members. The
memory effect of ordinary delete is an explicit builtin contract. The
patched BRiCk theorem composes this cleanup with native allocation,
placement construction, and relocation for successful slow appends.
Allocation failure remains open.
[`StockTrailGrowthProof.v`](theories/cadical/StockTrailGrowthProof.v)
[`StockTrailAllocatorProof.v`](theories/cadical/StockTrailAllocatorProof.v)
[`StockTrailSlowAppendProof.v`](theories/cadical/StockTrailSlowAppendProof.v)
[`StockTrailRelocationProof.v`](theories/cadical/StockTrailRelocationProof.v)
[`StockTrailPublishProof.v`](theories/cadical/StockTrailPublishProof.v)
[`StockTrailDeallocateProof.v`](theories/cadical/StockTrailDeallocateProof.v)
[`StockSplitConstructorProof.v`](patches/StockSplitConstructorProof.v)

The `new_trail_level` theorem checks the signed increment, the native
`push_back` call on `Internal::control`, and the destruction of
`Level(lit, trail.size())` at the end of the full expression. The
temporary argument proof checks `trail.size()` and its conversion to
`int` for representable sizes and both initializer argument orders.
The spare-capacity theorem uses the SDK's native append and assumes an
aligned raw slot. The full-capacity theorem uses the patched BRiCk build
and the successful allocation, relocation and release contracts below.
Separate proofs check the
short-circuit returns from `ask_decision` and `notify_decision` with
external propagation disabled, and the read of the global decision
reason from a live cell.
[`StockControlVectorProof.v`](theories/cadical/StockControlVectorProof.v)
checks the native `Level::reset()` writes and the libc++ `emplace_back`
method around its two append paths. The method reads the actual end and
capacity pointers, uses their ordering to select in-place construction
or growth, publishes the new end, returns a reference to the new
element, and destroys its local cursor. The contract requires
comparable endpoints and a proof for the selected branch that supplies
the live new element.
[`StockControlTransactionProof.v`](theories/cadical/StockControlTransactionProof.v)
checks how the in-place helper initializes its transaction, advances
the position, and exits its scope on success. The constructor stores
the vector reference, its old end, and the planned end one slot later.
The destructor publishes the advanced position, compares it with the
planned end to bypass recovery on success, and destroys the transaction
fields. Rocq also checks that the pinned `__to_address` specialization
returns its input pointer. Transaction recovery and native assignment
updates remain open.
[`StockLevelMoveProof.v`](theories/cadical/StockLevelMoveProof.v)
checks the native `Level(int, int)` constructor and its call to
`reset()`. It also checks the compiler-provided move constructors for
`Level` and its `seen` record. The constructors initialize distinct destination
storage with all four source integers and preserve the source.
The pinned `std::forward` call supplies the source xvalue. The native
placement `operator new` returns the address it receives. The
`std::allocator<Level>::construct` theorem composes those operations
and returns the initialized object with its storage provenance from a
non-null, aligned 16-byte slot. The pinned `allocator_traits::construct`
wrapper calls the proved method and releases the temporary arguments.
[`StockControlConstructProof.v`](theories/cadical/StockControlConstructProof.v)
checks the call from the vector's in-place helper, including evaluation
in all permitted argument orders. The in-place theorem consumes the
raw spare-slot storage at the transaction position and returns the new
entry with its provenance and the published end pointer. The caller must
supply that raw storage and the validity of the next pointer.
[`StockControlAnnotationProof.v`](theories/cadical/StockControlAnnotationProof.v)
checks the release annotation, including the reads of the vector's
begin, end, and capacity fields and the old and new endpoint calculations.
It connects the transaction's actual annotation call to the in-place
helper. The resulting theorem starts from a prepared vector with spare
capacity and aligned raw storage, constructs the new entry, and publishes
the new end.
[`StockControlAppendProof.v`](theories/cadical/StockControlAppendProof.v)
connects that helper to the stock C++17 `emplace_back` spare-capacity branch.
The theorem derives the pointer comparison for a buffer with a concrete
address and valid end and capacity pointers. It checks the local cursor
increment, final write to the vector end, and returned reference to the
appended slot.
[`StockControlPushProof.v`](theories/cadical/StockControlPushProof.v)
proves the common `push_back(Level&&)` wrapper. It evaluates the
pinned `std::move<Level&>` specialization under BRiCk's builtin
semantics, calls native `emplace_back`, and discards the returned
reference. The regular build instantiates the wrapper for spare capacity.
The optional patched build also instantiates it for growth.
[`StockControlGrowthProof.v`](theories/cadical/StockControlGrowthProof.v)
checks the pinned `__recommend` method for a successful request.
It discharges the capacity read using the native vector fields and checks
the length guard, half-limit threshold, and cleanup of the two const
locals. Below the half-limit threshold, it checks the unsigned doubling,
materializes the const temporary, evaluates both permitted argument orders
of the original `std::max` call, reads the selected value, and destroys the
temporary. The method uses the proved `max_size()` call, which evaluates
the allocator and signed difference limits in both permitted argument
orders, reads the reference selected by `std::min`, and destroys both
temporaries. Its contract requires the initialized SDK signed limit cell.
[`StockControlLimitsProof.v`](theories/cadical/StockControlLimitsProof.v)
checks the native allocator's division by `sizeof(Level)` and the
forwarding call through `allocator_traits`. It also proves the unsigned
comparison used by the SDK's min and max and the signed-limit query given
the initialized `__max` cell. Static initialization of that cell remains
open.
[`StockControlExtremumProof.v`](theories/cadical/StockControlExtremumProof.v)
checks the unsigned-long min and max wrappers, including all permitted
argument orders, the default comparator's constructor and destructor,
and return of the first reference on ties. The vector uses these contracts
in its growth recommendation and maximum-size query.
[`StockControlSlowAppendProof.v`](theories/cadical/StockControlSlowAppendProof.v)
checks the first declaration of the pinned full-capacity append method.
It evaluates both native size reads, checks `size() + 1`, applies the
growth recommendation, and passes the old size and existing allocator
to the split-buffer constructor. It checks call argument cleanup and
installs the destructor in the `__v` scope continuation. The contract
requires a proof of the pinned constructor body.
[`StockSplitBufferFieldsProof.v`](theories/cadical/StockSplitBufferFieldsProof.v)
checks the constructor's copy of the returned allocation pointer and count,
and its final begin, end, and capacity assignments. The pointer arithmetic
requires valid pointers at the requested start and returned count offsets.
The defaulted allocation-result destructor consumes the result record
and its two fields at scope exit.
[`StockSplitAllocateProof.v`](theories/cadical/StockSplitAllocateProof.v)
checks the pinned C++17 `__allocate_at_least` wrapper and its call from
the constructor. The result contains the requested count and the
allocator's returned pointer. The positive-capacity body theorem
composes that call, result cleanup, and final pointer assignments.
It starts after the member initializers and requires a successful
contract for the pinned `allocator<Level>::allocate` method with valid
pointers at the two offsets.
[`StockLevelAllocatorProof.v`](theories/cadical/StockLevelAllocatorProof.v)
checks the successful native allocator method, including the size guard,
the runtime branch, and both allowed argument orders of
`__libcpp_allocate`. The lower libc++ function checks the byte count,
skips aligned allocation for the pinned 4-byte alignment, and returns the
ordinary allocation result as a `Level*`. The split-buffer body theorem
uses the composed allocator proof. Its premises include the pinned type
layout, the supported count range, the false runtime result of
`__builtin_is_constant_evaluated`, and successful ordinary
`__builtin_operator_new` with the required storage and valid offsets.
The pinned constructor initializes four fields through the anonymous
capacity record. The default BRiCk build reports this as unsupported.
The optional [BRiCk patch](patches/brick-indirect-member-initialization.patch)
and its targeted check cover selection of the indirect initializer
rule on the exact stock layout. The patch extends BRiCk's semantics
and adds a checked framing proof. The optional
[constructor proof](patches/StockSplitConstructorProof.v) uses that rule
to verify initialization and the successful positive-capacity body
together. Its allocation premise provides storage and valid offsets,
and its contract returns the exact split-buffer bounds and initialized
padding and allocator reference. The same optional module connects
the constructor call to all of the enclosing slow append. It checks the
full-capacity `emplace_back` branch through the returned element reference
and the `push_back` statement in `Internal::search_assign` through its
continuation. The theorems take the effects of successful allocation, bulk
copy, and ordinary delete as builtin contracts. Allocation failure and
adoption of the patch in the regular proof build remain open.

[`StockWatchLookupProof.v`](theories/cadical/StockWatchLookupProof.v)
checks the watch-table guard in `search_assign` from valid vector endpoints
and the pinned 24-byte watch-list element size. The guard passes the intact
table resources to either branch and takes the nonempty branch and
LRAT-chain continuation as premises. The `vlit` proof excludes the
minimum signed integer and checks that the index fits in an unsigned
integer. The `watches` subscript requires a valid reference to the
selected slot. The `watches(-lit)` declaration in `search_assign` obtains
that reference from ownership of the selected list and then hands the
intact table and list to the continuation. The inner guard requires a
representable unsigned length and checks the skip on an empty list. The
`ws[0]` binding and `&w` address calculation require a valid first slot
on the nonempty branch. The prefetch declaration and its call syntax are
pinned. The caller proof checks the fixed address cell, the variadic
pack for integers `0` and `1`, and argument cleanup. When both the table
and the selected list are nonempty, the theorem assumes
`stock_watch_prefetch_contract` at the global builtin address. This
contract returns the argument resources and a void result. Rocq checks
that BRiCk's builtin reader rejects the native fixed cell plus variadic
pack. The composed suffix theorems still require the contract when
both guards take the prefetch branch.

[`StockLratClearProof.v`](theories/cadical/StockLratClearProof.v)
checks the final `lrat_chain.clear()` statement for representable
size and capacity, initialized vector fields with valid endpoints,
ownership of the live entry range, and references to the pinned
allocator, address, and annotation helpers. The allocator path checks
the actual pointer decrement, address conversion, and scalar lifetime
end. The proof obtains validity of the original endpoint from the
initial end field and carries it through destruction to the native
`__annotate_shrink` call. It checks the wrapper's endpoint calculations
and invokes the existing proof of the release annotation's no-op body.
The composed spare-capacity theorem starts at the native trail append
and preserves the appended entry and the watch table through the
clear. It requires the initialized trail header and capacity fields,
valid slot resources, and the references to the append helpers. The
patched BRiCk build checks the same suffix for a full trail. Its
postcondition carries the newly allocated bounds and appended entry
through the clear. It uses the existing successful allocation,
`__builtin_memcpy`, and ordinary delete contracts. Both suffix theorems
require the prefetch contract when both watch guards are true.
The composed value and phase theorems start with a nonzero,
representable literal and its initialized absolute index. They require
ownership of both signed assignment bytes, the saved-phase slot, and the
initialized lucky-phase flag. They carry the exact opposite assignment
values and the conditional saved phase through the same suffix and
check destruction of the local sign byte.

[`StockAssignmentLevelProof.v`](theories/cadical/StockAssignmentLevelProof.v)
checks the setup of the pinned reason-clause range. It requires a live
clause header with initialized literals and size fields, the native
size of `int`, and a valid end pointer at the computed offset. The
theorem preserves the header and reason argument and hands the range
reference and both iterator cells to the loop continuation. The composed
scan requires valid pointers for the entire range, including its end,
and an iteration-body proof that preserves the cursor and returns
normally or with `continue`. A separate lemma derives pointer validity
from ownership of the clause's literal array. The scan proof checks the
comparison, the increment after either body outcome, and cleanup of
the two iterators and range reference. The native body theorem requires
an initialized literal cell, a live variable slot at the absolute
literal index, its level field, and the initialized accumulator. It
checks the self-literal guard, the variable lookup, the conditional
maximum update, and cleanup of each initialized local. The method proof
for the variable lookup lifts from the existing propagation AST using
Rocq's checked inclusion of both fragments extracted from
`propagate.cpp`. The composed scan derives each literal and level
cell from the two arrays. It requires each literal's absolute index to
fit in the variable table and preserves both arrays. The full method
theorem checks the short-circuit null test and the comparison with the
external reason sentinel. The comparison requires pointer comparability
when the reason is nonnull. Both fallback paths return the current solver
level without requiring clause storage. The clause path requires the live
arrays and returns the maximum level with zero as the initial value.
The call-site proof identifies the exact assignment statement inside the
nested reason tests of `search_assign`. It starts once that branch is
selected, with initialized literal and reason parameters and an
uninitialized `lit_level` cell. The proof evaluates both arguments in
either allowed order, invokes the checked method, destroys the argument
copies, and initializes the cell with the method's result.
The composed reason-selection proof starts at the declaration of
`lit_level`. A nonnull reason requires a C++ pointer-comparison resource
for the decision sentinel. The external sentinel comparison is needed
on the call branch, and the live arrays and index bounds are needed when
that branch scans a clause. The proof covers the null and decision
branches and the subsequent level-zero test. It hands the initialized
level, normalized reason, and the `lit_level` cleanup continuation to
the first variable-field write.
The method-entry theorem checks the preceding mode guard and local
declarations in the same translation unit as the reason selection.
It uses the checked inclusion of the propagation fragment for the
mode call, external-reason comparison, and variable-table subscript.
The theorem requires a representable literal, a valid table index and
slot reference, and the comparison resources for the separate C++
tests. It hands the variable binding and normalized reason to a
continuation for the remaining method body.
The clause-reason specialization discharges the record-write portion
of that continuation. It requires ownership of the written fields,
a valid selected slot in the variable-level array, and a trail size
representable as `int`. The proof opens the slot after the reason scan,
stores the computed level, native trail size and normalized reason,
and restores the array with the new level at the same index. It
preserves the live reason clause and carries the local cleanup
continuations to the counter increment.
The counter theorem extends the clause-reason path through the native
increment and the unit-learning guard. It starts with `num_assigned`
equal to the trail length and carries the incremented count and the
original local cleanup continuations to the sign declaration. The
level-zero branch requires a contract for the unit-learning statement.
The clause-reason phase theorem continues from the counter through
the signed-byte local, `set_val`, and the saved-phase branch. It
requires live signed assignment slots and an initialized phase slot
at the selected index. It verifies the native updates and carries
the sign local with its cleanup continuation to the trail append.
The spare-capacity specialization then checks the native trail
append with an aligned raw slot, valid next pointer, and initialized
vector bounds. It preserves the original buffer and capacity while
advancing the trail end and handing the constructed literal to the
watch lookup continuation.
The composed spare-capacity theorem proves the native `search_assign`
method for a clause reason through return. It reuses the watch lookup
and LRAT clear proof in the checked extension of the propagation
translation unit and discharges cleanup of `tmp`, `lit_level`, `v`,
`from_external`, and `idx`. The nonempty watch path uses the prefetch
contract, and the level-zero path uses the unit-learning contract.
The patched BRiCk growth theorem also supports a caller in a checked
extension of the propagation translation unit. It uses the existing
allocation, copy, and release contracts.

[`StockUnitLearningProof.v`](theories/cadical/StockUnitLearningProof.v)
checks the assignment counter increment from an unsigned count with
room for one more assignment. The branch proof reads `lit_level` and
reads `from_external` only at level zero. It takes a continuation
contract for the exact learning call when both tests succeed. A
separate method theorem for native `learn_unit_clause` checks dispatch
to the external diagnostic method, the `clause_id` preincrement and
initialization of `id` under a signed range precondition, and the
logging guards. It requires a null diagnostic solution pointer, clear
LRAT and FRAT flags, and a null proof pointer. It checks destruction
of `id` and method return using a contract for the native `mark_fixed`
call. The fixed-variable updates, enabled diagnostic and logging paths,
and the remaining assignment suffix are open. A separate call-site
theorem verifies the `search_assign` call to this native method under
the same disabled-logging assumptions and `mark_fixed` contract.

[`StockPropagationProof.v`](theories/cadical/StockPropagationProof.v)
anchors the inner loop in the pinned `Internal::propagate` AST. The
outer-loop body first evaluates `-trail[propagated++]` using the
pinned libc++ subscript implementation. The proof assumes ownership
of the selected trail cell, a counter that can be incremented, and a
literal that can be negated as an `int`. The exact call to
`watches(lit)` in the linked propagation AST requires live storage for
the vector at the native signed-literal index.
The cursor setup checks `Vec<Watch>::end()` against `buf + len` under a
valid endpoint premise, checks `begin()`, and initializes the native
`eow`, `j`, and `i` locals. The composed setup checks the native
cache-line tick update before entering the watch loop. Its arithmetic
premises bound the unsigned byte-count product plus 127 and the
resulting signed tick total. The `sizeof *i` proof uses the type's
layout without reading a watch. The blocker lookup starts with a
live local watch and a readable value
at its blocking literal's index in `vals`. It checks the pinned
`val(w.blit)` call, the lifetime of `b`, and the positive blocker
shortcut. The dispatch proof invokes the pinned `Watch::binary()`
implementation for the remaining cases. The call reads the cached
size from the watch record. For a negative blocker in the
binary branch, the proof checks just the read of `Watch::clause` and
the write of `Internal::conflict`. It requires the pointer fields and
record headers, and delivers a normal continuation without needing
the clause body. The composed iteration uses the actual const local
watch, cleans up both locals, and resumes the scan with the updated
conflict field. For a zero blocker the no-LRAT proof checks every
ordering of the C++17 proof-chain call arguments, the callee's early
return, and cleanup of the copies. The assignment call proves both
argument evaluation orders, dispatch to the exact `search_assign`
method in the merged propagation and reason-clause AST, and cleanup of
its argument copies. The zero-blocker watch-body theorem checks the
copy, lookup, dispatch, and local cleanup around the assignment. It
instantiates the concrete clause-reason assignment proof when LRAT
is disabled, both literal value cells are zero, and the trail has
spare capacity. It preserves the watch, appends to the trail, returns
the updated assignment resources, and increments `ticks`. The theorem
inherits the level-zero unit-learning and nonempty-watch prefetch
contracts from `search_assign`.
The long-clause proof covers the early break on a nonnull conflict.
With a null conflict pointer and a clear garbage bit, it covers the
tick increment, the exact `Clause::garbage()` call, and the live
clause's `Clause::begin()` call. The composed prefix also reads the first
two slots of the existing literal buffer and checks both operand
evaluation orders for the signed XOR expression. It requires that the
propagated literal match one of the two slots. The satisfied case also
checks the by-value call to `val(other)` and the write to
`j[-1].blit`. The write requires the cursor and ownership of the
destination's cached blocking literal. It preserves the clause
literals, assignment byte, and cursor, and discharges temporary
cleanup. The watch-body theorem further checks the input copy, both
cursor increments, and cleanup of the watch and blocker locals.
The gap theorem advances the writable interval by one slot while
preserving its length. The clause flags and initialized garbage-bit
cell are inputs.
The replacement search setup reads the native clause size and saved
position, computes both endpoints in the existing literal buffer, and
initializes `k` at the saved position, `r` to zero, and `v` to minus one.
It requires valid endpoint pointers and supplies all six locals and
their cleanup continuation to the first search loop.
The finite scan theorem checks the native cursor test and increment for
both endpoints. Its specialization supplies the candidate test from
ownership of the clause and assignment buffers. It verifies the load
and write to `r`, the native `val` call, and the signed comparison
after storing `v`. It proves that all earlier candidates were
negative, preserves both buffers, and reports the first nonnegative
candidate or the endpoint and last inspected value. The composed proof
checks the wraparound guard and cursor reset to `lits + 2`. It then
stores `k - lits` in `Clause::pos` under the clause size bound for
conversion to `int`. For a positive replacement value, Rocq checks the
branch test and the write of `r` to `j[-1].blit`. When the replacement
is unassigned, the composed theorems check both watch-vector capacity
cases. They check the value tests and the writes `lits[0] = other`,
`lits[1] = r`, and `*k = lit` under ownership of the three destination
cells. They invoke the verified `watch_literal` method at the native call
site, then decrement the old-list cursor and increment `ticks`.
`watch_literal` binds the replacement literal's watch list, constructs
the const temporary using `Clause::size`, copies it into the vector's
owned end slot via `Vec<Watch>::push_back`, and destroys the temporary
through the parsed compiler-provided destructor. An append with spare
capacity increments length and preserves the buffer and capacity. The native growth proof
computes the greater of the requested minimum and the initial capacity
of four or the old capacity doubled in unsigned arithmetic. The array
initializer proof checks the parsed default constructor for every slot
and supplies distinct, writable destinations for subsequent assignments.
Given the old watch records and the new slots, the copy-loop proof
checks the initial index, bounds test, native copy assignment and
increment. It preserves the old records and copies the same sequence
into the new buffer, leaving the unused suffix available.
The composed growth prefix checks the native `new Watch[new_cap]`
expression for positive array counts with representable byte requests
within BRiCk's array-size bound. It requires a successful
`operator new[]` call supplying non-null aligned storage for the
array and implementation overhead. It delivers the initialized array
and the BRiCk allocation token through the copy loop.
The `delete[]` proof for a non-null buffer requires its array allocation
token and destroys the live and spare slots in reverse order. Both the
non-null and null proofs take the resolved external deallocation call
as a BRiCk weakest-precondition premise. The installation proof checks
the stores to `buf` and `cap` without reading the old pointer, and
preserves `len`. The composed theorem checks the entire native
`Vec<Watch>::grow` method under those allocation and deallocation
premises and returns the ordered watch prefix, unused slots, and the
allocation token for the installed buffer. The full-capacity
`push_back` proof follows the equality guard and the native
`grow(len + 1)` call, then appends the source watch to the preserved
sequence. It requires a separately owned source watch and retains the
allocator premises. The full-capacity `watch_literal` theorem supplies
that source by constructing the const temporary, calls the checked
append path, and destroys the temporary. The full-capacity propagation
theorem retains the allocator premises. For final compaction, the
guard proof compares valid cursors into the same watch buffer and
checks that equal cursors skip compaction. The caller proof links
native `Vec<Watch>::begin` and proves that `j - ws.begin()` equals
the write cursor's index when the pointer difference is nonnegative
and representable as `long`. The native shrink-only `resize` proof
updates the length while preserving the existing buffer and storage.
The copy-loop theorem assumes valid cursor positions, ownership of
the unread watch records, and writable slots in the positive gap
between cursors. It checks each `*j++ = *i++` assignment and preserves
the order of the unread watches when the ranges overlap. The composed
theorem runs that loop and calls `resize` at the final write position.
The local watch declaration composes both cursor increments,
`Watch::operator=` with either distinct or coincident cursors,
and the generated copy constructor's three field initializers.
The pass theorem for positive blockers and negative binary blockers
assumes coincident starting cursors, valid vector positions, and
assignment ownership that lends the corresponding readable cell
for each blocker. It preserves the array and assignment resources
and returns the final conflict pointer in native scan order. Both
cursors reach the end, so the compaction guard skips resizing.
The early-exit theorem also covers a prefix of these watches followed
by a non-satisfied, non-binary watch when a conflict is pending.
It checks the release-build branch through local cleanup and preserves
the conflict and unread suffix. Both cursors advance past the triggering
watch and remain equal, so this path skips resizing as well.
Both iteration theorems compose trail selection, watch-list lookup,
cursor initialization, the cache-line charge, the scan, and scope
cleanup in the pinned outer-loop body. The outer-loop proof checks
short-circuit evaluation of `!conflict && propagated != trail.size()`
and invokes the pinned libc++ size method from the linked decision AST
only when there is no pending conflict. The repeated-iteration theorem
allows the trail base and length to change. It assumes a bound on the
trail length and a body proof that increments `propagated` once and
preserves that bound. The inner scan can also carry changing solver
state between watches when each verified iteration retains its watch.
Instantiating these loop theorems with a full invariant for unit
assignments and long-clause propagation remains open.
The concrete allocator, the long-clause unit outcome, the composed call
with trail growth, and LRAT chain construction remain open. The garbage test uses the exact parsed `Clause::garbage()`
and `Clause::get_flag()` methods. Rocq checks that the parsed
`GARBAGE_BIT` initializer evaluates to 512. The method proof assumes
ownership of the clause flags and the initialized constant cell. For a
nonpositive blocker, a null conflict pointer, and a garbage long
clause, the full watch-body theorem checks the copy, the tick increment,
the write cursor decrement, `continue`, and local cleanup. It returns
a writable destination slot and advances only the read cursor.
The scan theorem allows arbitrarily interleaved positive blockers and
garbage long watches, with a null conflict pointer throughout. It
requires readable assignment bytes and, for each discard, a long clause
with a set garbage bit. The tick counter must have room for the number
of discards. The theorem maintains a disjoint writable gap and
preserves the order of retained watches. Its final compaction calls
the native resize path when the cursors differ, preserving the buffer
and its capacity. The outer-iteration theorem uses the exact trail
and watch-table lookup and includes both the cache-line charge and
the tick for each drop. The combined scan and compaction also cover
a live long clause with a satisfied other watched literal. For that
case the scan borrows the exact clause header, first two literals,
assignment bytes, and flags from the caller. The proof derives the
new cached blocker and charges one tick for the refresh. The vector
keeps the resulting watches in order with the original capacity.
The early-exit theorem composes this prefix with false binary blockers
and the pending-conflict break. Its premises describe the watch at each
read position and the resulting conflict pointer. False binary blockers
replace the pending pointer without a tick charge. At the nonpositive
long blocker with a pending conflict, the scan keeps the watch and reads
no clause contents. Its compaction preserves the unread suffix and only
resizes if the two cursors differ. For a live long clause, the separate
conflict-body theorem starts with a clear garbage bit and no pending
conflict. It checks the cached blocker and the actual lookup of the
other watched literal. It requires that the other literal and every
candidate in the two search ranges are false. The C++ body saves the
wrapped cursor position, stores the exact clause pointer, and exits
with the watch retained and its gap length preserved. Combining that
exit with the scan uses a caller-owned representation of the live
clause and assignment bytes. The proof charges one extra tick for
the live conflict and verifies both compaction outcomes. If the scan
exhausts the vector with a pending binary conflict, it preserves
that pointer during compaction. The satisfied-replacement watch-body
theorem matches the result of the wrapped search against a witness for
the first nonnegative candidate. It then checks the saved position,
the cached blocker store, and local cleanup. Its postcondition retains the watch
and preserves the writable gap. The exhaustion proof composes satisfied
replacements with the shared scan. It borrows the clause and assignment
data and restores the state at the next read position with the newly
stored clause position. It keeps the selected blockers in order during
compaction. For a zero-valued selected candidate, the complete native
watch-body proof runs from blocker lookup through the wrapped search,
saved position, three-cell update, destination append, and local cleanup.
It preserves the intervening literals. The source read cursor advances,
the write cursor returns to its original position, the writable gap grows
by one slot, and the body charges two ticks. The exhaustion theorem
composes these moves and satisfied replacements with the shared scan and
native compaction. At each move, the caller supplies the clause and
destination ownership and restores the updated state for the next read
position. The destination index differs from the source index because
the source literal is false and the selected literal is unassigned. The
full-capacity case uses the allocator and deallocator premises of native
vector growth. The same replacement prefix composes with a pending
binary-conflict exit and a live long-clause conflict exit. Both use
caller-supplied state at the stopping position and preserve the unread
suffix in native order during compaction. The position-indexed scan
specifies the assignment observations separately at each read position.
It includes binary units under a non-LRAT native `search_assign` contract
that restores the value-buffer pointer and returns updated owned solver
state. Binary units preserve the pending conflict and retain the watch.
The pass proofs carry those changes through exhaustion and both conflict
exits. The long-clause unit path checks the exhausted search and branch
tests, then the non-LRAT chain call, assignment call under a
caller-supplied native `search_assign` contract, and tick update.
The chronological dispatch reads `opts.chrono` from the solver. For
`chrono <= 1`, it keeps the watch and the source cursor. Its enabled
branch reads the assigned and pivot levels after assignment. The proof that
the assigned reason level has a witness in the unwatched literals uses
the maximum-level result and a smaller pivot level. The shared scan
checks both the retaining and moving iterations under the supplied
assignment contract. The move is composed from the native level
comparison, first-match loop, clause stores, append, and cursor
decrement. Ordered variable-table observations, clause and assignment
ownership, and the append contract are supplied at the current read
position. Both append capacity cases have source-connected contracts,
with allocator and deallocator premises for growth. The scan hands the
updated state to the next read position and composes with exhaustion and
both conflict exits.
Whole-iteration proofs compose these scans with the native trail
selection, watch-table lookup, cursor setup, cache-line charge, and local
cleanup. The caller supplies the entry ownership transition and the
indexed scan states. The body lends the trail and watch table to those
states so they can record trail relocation and destination watch updates.
The method is pinned to the parsed `Internal::propagate()` symbol. Its
contract checks the loop framework, local initialization and cleanup,
and `!conflict` result. It requires contracts for entry and post-loop
accounting, and a solver-wide invariant to select and compose the
indexed iteration cases across propagation calls.

[`StockLevelRelocationProof.v`](theories/cadical/StockLevelRelocationProof.v)
checks the pinned `Level` relocation specialization from the runtime
guard through the single bulk copy. It assumes the runtime
constant-evaluation result, initialized SDK trait cells, the pinned layout,
the supported range of source pointers, and a successful
`__builtin_memcpy` contract for the exact destination, source, and byte
count. The builtin's memory effect and object lifetime transfer remain
premises.
[`StockControlSwapProof.v`](theories/cadical/StockControlSwapProof.v)
checks the full pinned swap method on its normal return path. The proof
connects the initial annotation, native relocation, three pointer swaps,
and final annotation to the exact method body. It requires the
split-buffer begin pointer at the old vector's size within the new
allocation and valid initialized endpoint fields. It establishes
published bounds and equal first, begin, and end pointers for the old
allocation, and carries through the memory resources supplied by the
copy contract.

[`StockSplitCleanupProof.v`](theories/cadical/StockSplitCleanupProof.v)
checks the `clear()` call chain, including the `false_type` tag's
lifetime and the empty destruction loop. It also checks the
destructor's null guard and the exact native deallocation arguments. The argument proof assumes
a well-typed allocator reference and a capacity pointer representing
the original allocation's one-past-the-end address. It computes the
count from that pointer and the old base.

[`StockLevelDeallocateProof.v`](theories/cadical/StockLevelDeallocateProof.v)
composes that guard and argument evaluation with the allocator traits,
allocator, and libc++ deallocation wrappers. On the non-null branch,
the theorem assumes the runtime constant-evaluation result and the
memory effect of unsized `__builtin_operator_delete` at the original
allocation base. The null branch retains the precondition without
calling delete. The full destructor theorem checks both statements and
implicit member teardown, and the scope-exit theorem connects it to the
local `__v`. These theorems require the initialized split-buffer fields,
including both padding subobjects of the capacity record. The
slow-append theorem composes entry construction and end-pointer
advancement with the exact swap call, the return of the published end,
and this scope exit. It takes a prepared new allocation with an
aligned raw slot, an initialized split-buffer object with its allocator
reference and padding, a copy contract, and a release contract for the
non-null old allocation.
[`StockControlAnnotationProof.v`](theories/cadical/StockControlAnnotationProof.v)
checks the pinned release methods on either side of publication and
assumes valid endpoint addresses represented by the vector fields and
the supplied size. The full-capacity `emplace_back` proof starts with
valid initialized bounds and a representable capacity request. It
checks dispatch, the exact call to the slow append, the cursor write,
and the returned reference. The growth proof for `push_back` preserves
the resulting vector bounds and entry. The proof of
`Internal::new_trail_level` in the patched build calls this growth proof
and checks destruction of the temporary argument on return. Exceptional
paths remain open.
[`SHA256SUMS`](SHA256SUMS) pins the local translation-unit inputs, extraction
scripts, and resulting ASTs.

- The checked semantics rely on the Rocq kernel, the loaded Stdlib and
  BRiCk/Iris foundations, and the C++ semantics and program logic supplied by
  BRiCk. The connection from C++ source to those semantics relies on Clang,
  `cpp2v`, its extraction flags, and the SDK headers. The stock caller
  extraction sets `-fno-sized-deallocation` to match the delete overload
  used by the default ARM64 Apple Clang release build. The ASTs were
  reproduced on ARM64 macOS with SDK 26.5 and SkyLabs workspace commit
  `52fb758996f241779b31d1ac9179b1f5199be701`.
- The solve theorems start from their specified kernel representations. The
  incremental theorem assumes `cadical_inc_prepared_kernelR`, including
  `IncPrepared` and its arena and resource conditions. The host dispatcher,
  wide-clause polarity index, allocation and arena preparation, and
  cached-result handling in
  [`internal.cpp`](../src/internal.cpp) are outside that theorem. The theorem
  specifies SAT and UNSAT from the prepared state. Host-level allocation,
  input, and limit errors and interruption are outside its result contract.
  The archive invariant requires distinct variables in each finalized original
  clause. The kernel's `add_lit` specification preserves that property, and
  `ingest_clause_slice` uses it during restoration. The host polarity index
  must establish the same property when staging an original clause.
- The public API and CLI integration, proof logging, external propagation,
  the default `--verifiedkernel=0` solver path, and compiler and executable
  behavior are outside the kernel theorems. The dispatcher selects the
  incremental kernel for eligible `--verifiedkernel` solves. Exact search and
  inprocessing progress parity with `--verifiedkernel=0` remains open.
- The stock queue walk theorem starts from a finite chain of assigned
  variables followed by an unassigned variable, with ownership of the
  corresponding tables and room in the skip counter. The stock enqueue
  and dequeue theorems check the queue header and link table under
  ownership of the buffer and the specified in-bounds slots.
