#!/bin/sh
# Reproducible batch check of the Isabelle/AutoCorres2 MiniSAT development
# (session MiniSat_AC2 in isabelle/ROOT: core solver Top2, simplifier Simp_Top2,
# C API wrappers Api_Access/Api_Add/Api_Solve, and GC hook Simp_GCO).
#
#   1. regenerate isabelle/core/core.c from isabelle/core/core_all.c.in
#   2. check its sha256 against the value recorded in isabelle/core/README.md
#   3. L4V_ARCH=ARM64 isabelle build ... MiniSat_AC2   -> isabelle/build.log
#   4. scripts/audit_isabelle.sh (static audit)        -> isabelle/audit.log
#
# Environment overrides:
#   ISABELLE       isabelle executable            (default: isabelle on PATH)
#   AFP_THYS       AFP thys directory             (default: ../isabelle/afp/thys)
#   TIMEOUT_SCALE  build option timeout_scale     (default: 2)
#   BUILD_OPTS     extra arguments for isabelle build (default: -b)
#
# The AutoCorres2_Main heap must already exist and must have been built with
# L4V_ARCH=ARM64 (isabelle/provenance.json: autocorres2.heap_build_command).
# The session covers all 136 core, simplifier and API theories.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

ISABELLE=${ISABELLE:-isabelle}
if [ -z "${AFP_THYS:-}" ]; then
  if [ -d "$root/../isabelle/afp/thys/AutoCorres2" ]; then
    AFP_THYS="$root/../isabelle/afp/thys"
  else
    AFP_THYS="$root/../../isabelle/afp/thys"
  fi
fi
TIMEOUT_SCALE=${TIMEOUT_SCALE:-2}
BUILD_OPTS=${BUILD_OPTS:--b}

if [ ! -d "$AFP_THYS/AutoCorres2" ]; then
  echo "AFP AutoCorres2 not found under $AFP_THYS (set AFP_THYS)" >&2
  exit 2
fi

echo "== 1. regenerate isabelle/core/core.c"
clang --version | head -n 1
sh scripts/autocorres_preprocess.sh isabelle/core/core_all.c.in isabelle/core/core.c

echo "== 2. core.c hash"
expected=$(sed -n 's|^isabelle/core/core.c  *\([0-9a-f]\{64\}\)$|\1|p' isabelle/core/README.md)
actual=$(shasum -a 256 isabelle/core/core.c | cut -d' ' -f1)
if [ -z "$expected" ]; then
  echo "no core.c hash recorded in isabelle/core/README.md" >&2
  exit 1
fi
if [ "$actual" != "$expected" ]; then
  echo "MISMATCH: core.c $actual, README.md records $expected" >&2
  echo "(different clang, stub headers or C sources; see isabelle/core/README.md)" >&2
  exit 1
fi
echo "ok $actual"

echo "== 2b. symbol-encoded copy of the session (build/isabelle-batch)"
# The theories are stored with Unicode symbols (PIDE AI option
# pide_ai_unicode_symbols_disk); plain `isabelle build` reads the ASCII
# encoding (\<open> etc.). Recode a copy; `isabelle symbols` is a bijective
# recoding, so the copy has the same content modulo symbol representation.
batch="$root/build/isabelle-batch"
rm -rf "$batch"
mkdir -p "$batch"
cp -R isabelle/ROOT isabelle/alloc isabelle/core isabelle/theories "$batch/"
find "$batch" -name '*.thy' -print0 | xargs -0 "$ISABELLE" symbols
if grep -rl '‹' "$batch" --include='*.thy' >/dev/null; then
  echo "symbol recoding left Unicode cartouches in $batch" >&2
  exit 1
fi
echo "ok $(find "$batch" -name '*.thy' | wc -l | tr -d ' ') theories"

echo "== 3. isabelle build MiniSat_AC2 (log: isabelle/build.log)"
build_status=0
{
  echo "# scripts/check_isabelle.sh, $(date -u '+%Y-%m-%dT%H:%M:%SZ')"
  echo "# git HEAD $(git rev-parse HEAD)$(git diff --quiet HEAD -- isabelle c scripts || echo ' (isabelle/, c/ or scripts/ modified)')"
  echo "# core.c sha256 $actual"
  echo "# $("$ISABELLE" version)"
  # shellcheck disable=SC2086
  echo "# L4V_ARCH=ARM64 $ISABELLE build -d $AFP_THYS -d build/isabelle-batch -v -o timeout_scale=$TIMEOUT_SCALE $BUILD_OPTS MiniSat_AC2"
  # shellcheck disable=SC2086
  L4V_ARCH=ARM64 "$ISABELLE" build -d "$AFP_THYS" -d "$batch" -v \
    -o timeout_scale="$TIMEOUT_SCALE" $BUILD_OPTS MiniSat_AC2 2>&1 || build_status=$?
  echo "# exit status $build_status"
} > isabelle/build.log
tail -n 5 isabelle/build.log

echo "== 4. static audit (log: isabelle/audit.log)"
audit_status=0
sh scripts/audit_isabelle.sh > isabelle/audit.log 2>&1 || audit_status=$?
tail -n 12 isabelle/audit.log

if [ "$build_status" -ne 0 ] || [ "$audit_status" -ne 0 ]; then
  echo "FAILED (build $build_status, audit $audit_status)" >&2
  exit 1
fi
echo "OK: MiniSat_AC2 built and audit passed"
