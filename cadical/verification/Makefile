# Native macOS Rocq + BRiCk verification Makefile for CaDiCaL
#
# Structure (4-layer variant-modular architecture):
#   Layer 0 (theories/spec/)    : C++-independent SAT/CDCL & bit-packing math
#   Layer 1 (theories/iface/)   : Variant-agnostic BRiCk Rep interfaces & theorems
#   Layer 2 (theories/ast/)     : cpp2v-generated ASTs directly from ../src/
#   Layer 3 (theories/cadical/) : Concrete CaDiCaL BRiCk proofs instantiating Layer 1

SKYLABS_WS ?= $(abspath ../../../skylabs/workspace)

BIN_DIR := $(SKYLABS_WS)/_build/install/default/bin
LIB_DIR := $(SKYLABS_WS)/_build/install/default/lib
ROCQLIB := $(LIB_DIR)/coq
SKYLABS_CONTRIB := $(ROCQLIB)/user-contrib/skylabs
CPP2V := $(BIN_DIR)/cpp2v
ROCQ := $(BIN_DIR)/rocq
SDKROOT := $(shell xcrun --show-sdk-path)

ROCQ_ENV := PATH="/opt/homebrew/opt/llvm/bin:$(BIN_DIR):/opt/homebrew/bin:$$PATH" \
            OCAMLPATH="$(LIB_DIR):$${OCAMLPATH:-}" \
            ROCQLIB="$(ROCQLIB)" \
            SDKROOT="$(SDKROOT)"

ROCQFLAGS := -Q theories CaDiCaLVerif \
             -Q "$(SKYLABS_CONTRIB)" skylabs

SPEC_V := \
	theories/spec/SatModel.v \
	theories/spec/BitLayout.v \
	theories/spec/FlagsModel.v \
	theories/spec/ClauseModel.v \
	theories/spec/QueueModel.v \
	theories/spec/StockQueueOrder.v \
	theories/spec/CdclModel.v \
	theories/spec/InprocessingModel.v \
	theories/spec/TerminationModel.v \
	theories/spec/AdvancedInprocModel.v \
	theories/spec/IncrementalModel.v

IFACE_V := \
	theories/iface/CoreIfaces.v \
	theories/iface/VariantSoundness.v \
	theories/iface/KernelIface.v \
	theories/iface/InprocessingIface.v \
	theories/iface/IncrementalIface.v

AST_V := \
	theories/ast/cadical_core_cpp.v \
	theories/ast/cadical_inc_cpp.v \
	theories/ast/cadical_queue_cpp.v \
	theories/ast/cadical_stock_queue_caller_cpp.v \
	theories/ast/cadical_stock_assignment_level_cpp.v \
	theories/ast/cadical_stock_unit_learning_cpp.v \
	theories/ast/cadical_stock_propagate_cpp.v

CADICAL_V := \
	theories/cadical/SupportCheck.v \
	theories/cadical/UtilProof.v \
	theories/cadical/FlagsProof.v \
	theories/cadical/VarWatchProof.v \
	theories/cadical/BrickTac.v \
	theories/cadical/StockQueueSearchProof.v \
	theories/cadical/KernelArena.v \
	theories/cadical/TrailProof.v \
	theories/cadical/ArenaExtendProof.v \
	theories/cadical/CdclCoreProof.v \
	theories/cadical/InprocBaseProof.v \
	theories/cadical/InprocProof.v \
	theories/cadical/ClauseProof.v \
	theories/cadical/QueueProof.v \
	theories/cadical/StockQueueCursorProof.v \
	theories/cadical/StockQueueLinkProof.v \
	theories/cadical/StockQueueTableProof.v \
	theories/cadical/StockQueueBumpProof.v \
	theories/cadical/StockQueueCallerProof.v \
	theories/cadical/StockScoreHeapProof.v \
	theories/cadical/StockScoreExchangeProof.v \
	theories/cadical/StockScoreShrinkProof.v \
	theories/cadical/StockScoreOrderProof.v \
	theories/cadical/StockScoreRemovalProof.v \
	theories/cadical/StockScoreSelectorProof.v \
	theories/cadical/StockDecisionDispatchProof.v \
	theories/cadical/StockSatisfiedProof.v \
	theories/cadical/StockRandomSequenceProof.v \
	theories/cadical/StockRandomScheduleMathProof.v \
	theories/cadical/StockRandomGeneratorProof.v \
	theories/cadical/StockRandomCandidateProof.v \
	theories/cadical/StockRandomDecisionProof.v \
	theories/cadical/StockPhaseChoiceProof.v \
	theories/cadical/StockDecideCallProof.v \
	theories/cadical/StockTrailDecisionProof.v \
	theories/cadical/StockAssignmentLevelProof.v \
	theories/cadical/StockUnitLearningProof.v \
	theories/cadical/StockWatchLookupProof.v \
	theories/cadical/StockPropagationProof.v \
	theories/cadical/StockLratClearProof.v \
	theories/cadical/StockTrailConstructProof.v \
	theories/cadical/StockTrailTransactionProof.v \
	theories/cadical/StockTrailAnnotationProof.v \
	theories/cadical/StockTrailGrowthProof.v \
	theories/cadical/StockTrailAllocatorProof.v \
	theories/cadical/StockTrailSlowAppendProof.v \
	theories/cadical/StockTrailRelocationProof.v \
	theories/cadical/StockTrailPublishProof.v \
	theories/cadical/StockTrailSplitCleanupProof.v \
	theories/cadical/StockTrailDeallocateProof.v \
	theories/cadical/StockControlVectorProof.v \
	theories/cadical/StockControlTransactionProof.v \
	theories/cadical/StockLevelMoveProof.v \
	theories/cadical/StockControlConstructProof.v \
	theories/cadical/StockControlAnnotationProof.v \
	theories/cadical/StockControlAppendProof.v \
	theories/cadical/StockControlPushProof.v \
	theories/cadical/StockControlGrowthProof.v \
	theories/cadical/StockControlLimitsProof.v \
	theories/cadical/StockControlExtremumProof.v \
	theories/cadical/StockControlSlowAppendProof.v \
	theories/cadical/StockSplitBufferFieldsProof.v \
	theories/cadical/StockSplitAllocateProof.v \
	theories/cadical/StockLevelAllocatorProof.v \
	theories/cadical/StockLevelRelocationProof.v \
	theories/cadical/StockControlSwapProof.v \
	theories/cadical/StockSplitCleanupProof.v \
	theories/cadical/StockLevelDeallocateProof.v \
	theories/cadical/KernelProof.v \
	theories/cadical/IncBrickTac.v \
	theories/cadical/IncArenaProof.v \
	theories/cadical/IncRestoreProof.v \
	theories/cadical/AdvBinaryPassesProof.v \
	theories/cadical/AdvProbeShrinkProof.v \
	theories/cadical/AdvEquivPassesProof.v \
	theories/cadical/AdvElimPassesProof.v \
	theories/cadical/SearchLocalProof.v \
	theories/cadical/IncCoreExtractProof.v \
	theories/cadical/IncrementalSolveProof.v \
	theories/TopLevelTheorem.v

ALL_V := $(SPEC_V) $(IFACE_V) $(AST_V) $(CADICAL_V)
ALL_VO := $(ALL_V:.v=.vo)

.PHONY: all ast check-pins check-ast check-indirect-initializers regen-ast spec iface cadical clean

all: check-pins $(ALL_VO)

spec: $(SPEC_V:.v=.vo)
iface: $(IFACE_V:.v=.vo)
ast: $(AST_V:.v=.vo)
cadical: $(CADICAL_V:.v=.vo)

check-pins:
	shasum -a 256 -c SHA256SUMS

check-ast: check-pins
	@set -eu; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_ast.sh "$$tmp/core.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_inc_ast.sh "$$tmp/inc.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_queue_ast.sh "$$tmp/queue.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py "$$tmp/caller.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --assignment-level "$$tmp/assignment-level.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --unit-learning "$$tmp/unit-learning.v"; \
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --propagate "$$tmp/propagate.v"; \
	cmp theories/ast/cadical_core_cpp.v "$$tmp/core.v"; \
	cmp theories/ast/cadical_inc_cpp.v "$$tmp/inc.v"; \
	cmp theories/ast/cadical_queue_cpp.v "$$tmp/queue.v"; \
	cmp theories/ast/cadical_stock_queue_caller_cpp.v "$$tmp/caller.v"; \
	cmp theories/ast/cadical_stock_assignment_level_cpp.v "$$tmp/assignment-level.v"; \
	cmp theories/ast/cadical_stock_unit_learning_cpp.v "$$tmp/unit-learning.v"; \
	cmp theories/ast/cadical_stock_propagate_cpp.v "$$tmp/propagate.v"

check-indirect-initializers: check-pins
	@set -eu; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	mkdir "$$tmp/ast"; \
	cp theories/ast/cadical_stock_queue_caller_cpp.v "$$tmp/ast/"; \
	cp patches/StockIndirectInitializerCheck.v "$$tmp/"; \
	$(ROCQ_ENV) $(ROCQ) c -Q "$$tmp" CaDiCaLVerif -Q "$(SKYLABS_CONTRIB)" skylabs \
	  "$$tmp/ast/cadical_stock_queue_caller_cpp.v"; \
	$(ROCQ_ENV) $(ROCQ) c -Q "$$tmp" CaDiCaLVerif -Q "$(SKYLABS_CONTRIB)" skylabs \
	  "$$tmp/StockIndirectInitializerCheck.v"

regen-ast:
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_ast.sh theories/ast/cadical_core_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_inc_ast.sh theories/ast/cadical_inc_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_queue_ast.sh theories/ast/cadical_queue_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py theories/ast/cadical_stock_queue_caller_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --assignment-level theories/ast/cadical_stock_assignment_level_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --unit-learning theories/ast/cadical_stock_unit_learning_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" python3 scripts/gen_stock_queue_caller_ast.py --propagate theories/ast/cadical_stock_propagate_cpp.v

%.vo: %.v
	$(ROCQ_ENV) $(ROCQ) c $(ROCQFLAGS) "$<"

# Explicit inter-file dependencies
theories/spec/FlagsModel.vo: theories/spec/BitLayout.vo
theories/spec/ClauseModel.vo: theories/spec/BitLayout.vo theories/spec/SatModel.vo
theories/spec/StockQueueOrder.vo: theories/spec/QueueModel.vo
theories/spec/CdclModel.vo: theories/spec/SatModel.vo
theories/spec/InprocessingModel.vo: theories/spec/SatModel.vo theories/spec/CdclModel.vo
theories/spec/TerminationModel.vo: theories/spec/InprocessingModel.vo
theories/spec/AdvancedInprocModel.vo: theories/spec/SatModel.vo theories/spec/CdclModel.vo theories/spec/InprocessingModel.vo
theories/spec/IncrementalModel.vo: theories/spec/AdvancedInprocModel.vo
theories/iface/CoreIfaces.vo: theories/spec/SatModel.vo theories/spec/BitLayout.vo theories/spec/FlagsModel.vo theories/spec/ClauseModel.vo theories/spec/QueueModel.vo theories/spec/CdclModel.vo theories/spec/InprocessingModel.vo theories/spec/TerminationModel.vo
theories/iface/VariantSoundness.vo: theories/iface/CoreIfaces.vo
theories/iface/KernelIface.vo: theories/spec/CdclModel.vo theories/iface/CoreIfaces.vo
theories/iface/InprocessingIface.vo: theories/spec/InprocessingModel.vo theories/iface/KernelIface.vo
theories/iface/IncrementalIface.vo: theories/spec/IncrementalModel.vo theories/iface/InprocessingIface.vo
theories/cadical/SupportCheck.vo: theories/ast/cadical_core_cpp.vo
theories/cadical/UtilProof.vo: theories/ast/cadical_core_cpp.vo theories/spec/SatModel.vo theories/cadical/VarWatchProof.vo
theories/cadical/FlagsProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/CoreIfaces.vo theories/cadical/VarWatchProof.vo
theories/cadical/VarWatchProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/CoreIfaces.vo
theories/cadical/BrickTac.vo: theories/cadical/VarWatchProof.vo
theories/cadical/StockQueueSearchProof.vo: theories/ast/cadical_core_cpp.vo theories/ast/cadical_queue_cpp.vo theories/spec/QueueModel.vo theories/cadical/BrickTac.vo
theories/cadical/KernelArena.vo: theories/ast/cadical_core_cpp.vo theories/iface/InprocessingIface.vo theories/cadical/BrickTac.vo
theories/cadical/TrailProof.vo: theories/cadical/KernelArena.vo
theories/cadical/ArenaExtendProof.vo: theories/cadical/TrailProof.vo
theories/cadical/CdclCoreProof.vo: theories/cadical/ArenaExtendProof.vo
theories/cadical/InprocBaseProof.vo: theories/cadical/CdclCoreProof.vo
theories/cadical/InprocProof.vo: theories/cadical/InprocBaseProof.vo
theories/cadical/ClauseProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/CoreIfaces.vo theories/cadical/VarWatchProof.vo
theories/cadical/QueueProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/VariantSoundness.vo theories/cadical/VarWatchProof.vo theories/cadical/FlagsProof.vo theories/cadical/ClauseProof.vo
theories/cadical/StockQueueCursorProof.vo: theories/spec/StockQueueOrder.vo theories/cadical/QueueProof.vo theories/cadical/StockQueueSearchProof.vo
theories/cadical/StockQueueLinkProof.vo: theories/spec/StockQueueOrder.vo theories/cadical/QueueProof.vo theories/cadical/StockQueueSearchProof.vo
theories/cadical/StockQueueTableProof.vo: theories/cadical/StockQueueLinkProof.vo
theories/cadical/StockQueueBumpProof.vo: theories/cadical/StockQueueCursorProof.vo theories/cadical/StockQueueTableProof.vo theories/cadical/VarWatchProof.vo
theories/cadical/StockQueueCallerProof.vo: theories/ast/cadical_stock_queue_caller_cpp.vo theories/cadical/StockQueueBumpProof.vo
theories/cadical/StockScoreHeapProof.vo: theories/cadical/StockQueueCallerProof.vo
theories/cadical/StockScoreExchangeProof.vo: theories/cadical/StockScoreHeapProof.vo
theories/cadical/StockScoreShrinkProof.vo: theories/cadical/StockScoreHeapProof.vo
theories/cadical/StockScoreOrderProof.vo: theories/cadical/StockQueueCallerProof.vo
theories/cadical/StockScoreRemovalProof.vo: theories/cadical/StockScoreShrinkProof.vo theories/cadical/StockScoreExchangeProof.vo theories/cadical/StockScoreOrderProof.vo
theories/cadical/StockScoreSelectorProof.vo: theories/cadical/StockScoreRemovalProof.vo
theories/cadical/StockDecisionDispatchProof.vo: theories/cadical/StockScoreSelectorProof.vo
theories/cadical/StockSatisfiedProof.vo: theories/cadical/StockDecisionDispatchProof.vo
theories/cadical/StockRandomSequenceProof.vo: theories/cadical/StockSatisfiedProof.vo
theories/cadical/StockRandomScheduleMathProof.vo: theories/cadical/StockRandomSequenceProof.vo
theories/cadical/StockRandomGeneratorProof.vo: theories/cadical/StockRandomSequenceProof.vo
theories/cadical/StockRandomCandidateProof.vo: theories/cadical/StockRandomGeneratorProof.vo
theories/cadical/StockRandomDecisionProof.vo: theories/cadical/StockRandomCandidateProof.vo theories/cadical/StockRandomScheduleMathProof.vo
theories/cadical/StockPhaseChoiceProof.vo: theories/cadical/StockDecisionDispatchProof.vo
theories/cadical/StockDecideCallProof.vo: theories/cadical/StockPhaseChoiceProof.vo
theories/cadical/StockTrailDecisionProof.vo: theories/cadical/StockDecideCallProof.vo theories/cadical/StockLevelMoveProof.vo theories/cadical/StockControlPushProof.vo theories/cadical/StockSplitCleanupProof.vo
theories/cadical/StockAssignmentLevelProof.vo: theories/ast/cadical_stock_assignment_level_cpp.vo \
	theories/cadical/BrickTac.vo theories/cadical/StockQueueCallerProof.vo theories/cadical/VarWatchProof.vo \
	theories/cadical/StockQueueSearchProof.vo theories/cadical/StockScoreHeapProof.vo \
	theories/cadical/StockTrailDecisionProof.vo theories/cadical/StockUnitLearningProof.vo \
	theories/cadical/StockPhaseChoiceProof.vo theories/cadical/StockTrailConstructProof.vo \
	theories/cadical/StockTrailAnnotationProof.vo theories/cadical/StockWatchLookupProof.vo theories/cadical/StockLratClearProof.vo
theories/cadical/StockUnitLearningProof.vo: theories/ast/cadical_stock_unit_learning_cpp.vo \
	theories/cadical/BrickTac.vo theories/cadical/StockQueueCallerProof.vo theories/cadical/VarWatchProof.vo \
	theories/cadical/StockQueueSearchProof.vo theories/cadical/StockTrailDecisionProof.vo
theories/cadical/StockWatchLookupProof.vo: theories/cadical/StockTrailDecisionProof.vo theories/cadical/StockControlConstructProof.vo
theories/cadical/StockPropagationProof.vo: theories/ast/cadical_stock_propagate_cpp.vo theories/cadical/StockScoreRemovalProof.vo \
	theories/cadical/BrickTac.vo theories/cadical/StockQueueSearchProof.vo \
	theories/cadical/StockControlConstructProof.vo theories/cadical/VarWatchProof.vo \
	theories/cadical/StockAssignmentLevelProof.vo theories/cadical/StockTrailDecisionProof.vo \
	theories/cadical/StockQueueCallerProof.vo theories/cadical/StockWatchLookupProof.vo theories/cadical/StockScoreHeapProof.vo \
	theories/cadical/StockLevelMoveProof.vo
theories/cadical/StockLratClearProof.vo: theories/cadical/StockTrailDecisionProof.vo theories/cadical/StockScoreShrinkProof.vo theories/cadical/StockWatchLookupProof.vo \
	theories/cadical/StockTrailConstructProof.vo theories/cadical/StockTrailAnnotationProof.vo theories/cadical/StockPhaseChoiceProof.vo
theories/cadical/StockTrailConstructProof.vo: theories/cadical/StockTrailDecisionProof.vo theories/cadical/StockControlConstructProof.vo
theories/cadical/StockTrailTransactionProof.vo: theories/cadical/StockTrailConstructProof.vo
theories/cadical/StockTrailAnnotationProof.vo: theories/cadical/StockTrailTransactionProof.vo theories/cadical/StockScoreShrinkProof.vo
theories/cadical/StockTrailGrowthProof.vo: theories/cadical/StockTrailAnnotationProof.vo theories/cadical/StockControlGrowthProof.vo
theories/cadical/StockTrailAllocatorProof.vo: theories/cadical/StockTrailGrowthProof.vo theories/cadical/StockSplitAllocateProof.vo
theories/cadical/StockTrailSlowAppendProof.vo: theories/cadical/StockTrailAllocatorProof.vo
theories/cadical/StockTrailRelocationProof.vo: theories/cadical/StockTrailAllocatorProof.vo theories/cadical/StockControlSwapProof.vo
theories/cadical/StockTrailPublishProof.vo: theories/cadical/StockTrailRelocationProof.vo
theories/cadical/StockTrailSplitCleanupProof.vo: theories/cadical/StockTrailRelocationProof.vo
theories/cadical/StockTrailDeallocateProof.vo: theories/cadical/StockTrailSplitCleanupProof.vo theories/cadical/StockTrailPublishProof.vo theories/cadical/StockTrailSlowAppendProof.vo theories/cadical/StockLevelDeallocateProof.vo
theories/cadical/StockControlVectorProof.vo: theories/cadical/StockScoreHeapProof.vo
theories/cadical/StockLevelMoveProof.vo: theories/cadical/StockControlVectorProof.vo
theories/cadical/StockControlConstructProof.vo: theories/cadical/StockControlTransactionProof.vo theories/cadical/StockLevelMoveProof.vo
theories/cadical/StockControlAnnotationProof.vo: theories/cadical/StockControlConstructProof.vo theories/cadical/StockScoreShrinkProof.vo
theories/cadical/StockControlAppendProof.vo: theories/cadical/StockControlAnnotationProof.vo
theories/cadical/StockControlPushProof.vo: theories/cadical/StockControlAppendProof.vo
theories/cadical/StockControlGrowthProof.vo: theories/cadical/StockControlAnnotationProof.vo theories/cadical/StockScoreRemovalProof.vo theories/cadical/StockControlExtremumProof.vo
theories/cadical/StockControlLimitsProof.vo: theories/cadical/StockLevelMoveProof.vo theories/cadical/StockScoreRemovalProof.vo
theories/cadical/StockControlExtremumProof.vo: theories/cadical/StockControlLimitsProof.vo theories/cadical/StockControlConstructProof.vo
theories/cadical/StockControlSlowAppendProof.vo: theories/cadical/StockControlGrowthProof.vo
theories/cadical/StockSplitBufferFieldsProof.vo: theories/cadical/StockControlSlowAppendProof.vo
theories/cadical/StockSplitAllocateProof.vo: theories/cadical/StockSplitBufferFieldsProof.vo
theories/cadical/StockLevelAllocatorProof.vo: theories/cadical/StockSplitAllocateProof.vo
theories/cadical/StockLevelRelocationProof.vo: theories/cadical/StockLevelAllocatorProof.vo
theories/cadical/StockControlSwapProof.vo: theories/cadical/StockLevelRelocationProof.vo
theories/cadical/StockSplitCleanupProof.vo: theories/cadical/StockControlSwapProof.vo
theories/cadical/StockLevelDeallocateProof.vo: theories/cadical/StockSplitCleanupProof.vo
patches/StockSplitConstructorProof.vo: patches/StockSplitConstructorProof.v theories/cadical/StockTrailDeallocateProof.vo theories/cadical/StockLevelDeallocateProof.vo theories/cadical/StockControlPushProof.vo theories/cadical/StockTrailDecisionProof.vo \
	theories/cadical/StockLratClearProof.vo theories/cadical/StockWatchLookupProof.vo
	$(ROCQ_ENV) $(ROCQ) c $(ROCQFLAGS) -Q patches CaDiCaLVerif.patches "$<"
theories/cadical/StockControlTransactionProof.vo: theories/cadical/StockControlVectorProof.vo theories/cadical/StockScoreShrinkProof.vo
theories/cadical/KernelProof.vo: theories/ast/cadical_core_cpp.vo theories/spec/InprocessingModel.vo theories/iface/KernelIface.vo theories/iface/InprocessingIface.vo theories/cadical/VarWatchProof.vo theories/cadical/ClauseProof.vo theories/cadical/QueueProof.vo theories/cadical/InprocProof.vo
theories/cadical/IncBrickTac.vo: theories/ast/cadical_inc_cpp.vo theories/iface/IncrementalIface.vo theories/cadical/InprocProof.vo
theories/cadical/IncArenaProof.vo: theories/cadical/IncBrickTac.vo
theories/cadical/IncRestoreProof.vo: theories/cadical/IncArenaProof.vo
theories/cadical/AdvBinaryPassesProof.vo: theories/cadical/IncRestoreProof.vo
theories/cadical/AdvProbeShrinkProof.vo: theories/cadical/IncRestoreProof.vo
theories/cadical/AdvEquivPassesProof.vo: theories/cadical/IncRestoreProof.vo
theories/cadical/AdvElimPassesProof.vo: theories/cadical/IncRestoreProof.vo
theories/cadical/SearchLocalProof.vo: theories/cadical/IncArenaProof.vo
theories/cadical/IncCoreExtractProof.vo: theories/cadical/IncRestoreProof.vo
theories/cadical/IncrementalSolveProof.vo: theories/cadical/KernelProof.vo theories/cadical/AdvBinaryPassesProof.vo theories/cadical/AdvProbeShrinkProof.vo theories/cadical/AdvEquivPassesProof.vo theories/cadical/AdvElimPassesProof.vo theories/cadical/SearchLocalProof.vo theories/cadical/IncCoreExtractProof.vo
theories/TopLevelTheorem.vo: theories/spec/InprocessingModel.vo theories/iface/InprocessingIface.vo theories/cadical/SupportCheck.vo theories/cadical/UtilProof.vo theories/cadical/FlagsProof.vo theories/cadical/VarWatchProof.vo theories/cadical/ClauseProof.vo theories/cadical/QueueProof.vo theories/cadical/KernelProof.vo theories/cadical/IncrementalSolveProof.vo

clean:
	rm -f theories/*.vo theories/*.vos theories/*.vok theories/*.glob theories/.*.aux
	rm -f theories/*/*.vo theories/*/*.vos theories/*/*.vok theories/*/*.glob theories/*/.*.aux
	rm -f patches/*.vo patches/*.vos patches/*.vok patches/*.glob patches/.*.aux
