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
	theories/ast/cadical_inc_cpp.v

CADICAL_V := \
	theories/cadical/SupportCheck.v \
	theories/cadical/UtilProof.v \
	theories/cadical/FlagsProof.v \
	theories/cadical/VarWatchProof.v \
	theories/cadical/BrickTac.v \
	theories/cadical/KernelArena.v \
	theories/cadical/TrailProof.v \
	theories/cadical/ArenaExtendProof.v \
	theories/cadical/CdclCoreProof.v \
	theories/cadical/InprocBaseProof.v \
	theories/cadical/InprocProof.v \
	theories/cadical/ClauseProof.v \
	theories/cadical/QueueProof.v \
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

.PHONY: all ast check-pins check-ast regen-ast spec iface cadical clean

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
	cmp theories/ast/cadical_core_cpp.v "$$tmp/core.v"; \
	cmp theories/ast/cadical_inc_cpp.v "$$tmp/inc.v"

regen-ast:
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_ast.sh theories/ast/cadical_core_cpp.v
	$(ROCQ_ENV) CPP2V="$(CPP2V)" sh scripts/gen_inc_ast.sh theories/ast/cadical_inc_cpp.v

%.vo: %.v
	$(ROCQ_ENV) $(ROCQ) c $(ROCQFLAGS) "$<"

# Explicit inter-file dependencies
theories/spec/FlagsModel.vo: theories/spec/BitLayout.vo
theories/spec/ClauseModel.vo: theories/spec/BitLayout.vo theories/spec/SatModel.vo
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
theories/cadical/KernelArena.vo: theories/ast/cadical_core_cpp.vo theories/iface/InprocessingIface.vo theories/cadical/BrickTac.vo
theories/cadical/TrailProof.vo: theories/cadical/KernelArena.vo
theories/cadical/ArenaExtendProof.vo: theories/cadical/TrailProof.vo
theories/cadical/CdclCoreProof.vo: theories/cadical/ArenaExtendProof.vo
theories/cadical/InprocBaseProof.vo: theories/cadical/CdclCoreProof.vo
theories/cadical/InprocProof.vo: theories/cadical/InprocBaseProof.vo
theories/cadical/ClauseProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/CoreIfaces.vo theories/cadical/VarWatchProof.vo
theories/cadical/QueueProof.vo: theories/ast/cadical_core_cpp.vo theories/iface/VariantSoundness.vo theories/cadical/VarWatchProof.vo theories/cadical/FlagsProof.vo theories/cadical/ClauseProof.vo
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
