#!/bin/sh
# Preprocess a C-port translation unit for the AutoCorres2 C parser using
# only the verification stub headers in isabelle/c-stubs (no system headers).
# Usage: sh scripts/autocorres_preprocess.sh c/minisat_buffer.c isabelle/generated/buffer.c
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
clang -x c -E -P -C -nostdinc -I "$root/isabelle/c-stubs" -I "$root/c" -DMS_AUTOCORRES "$1" > "$2"
