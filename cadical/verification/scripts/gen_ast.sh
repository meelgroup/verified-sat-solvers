#!/bin/sh
set -eu

OUT="$1"
CPP2V="${CPP2V:-cpp2v}"
SDKROOT="${SDKROOT:-$(xcrun --show-sdk-path)}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/../.." && pwd)"

TMP_CPP="${TMPDIR:-/tmp}/cadical_core_tu_$$.cpp"
trap 'rm -f "$TMP_CPP"' EXIT

cat > "$TMP_CPP" <<'EOF'
#include "scalar_util.hpp"
#include "var.hpp"
#include "flags.hpp"
#include "clause.hpp"
#include "vec.hpp"
#include "queue.hpp"
#include "watch.hpp"
#include "arena.hpp"
#include "cdcl_kernel.cpp"

// Force template instantiation of core Vec<T> specializations used by Queue, Watch & CdclKernel
namespace CaDiCaL {
  template class Vec<Link>;
  template class Vec<Watch>;
  template class Vec<Watches>;
  template class Vec<Clause *>;
  template class Vec<int>;
}
EOF

"$CPP2V" --no-templates -v -o "$OUT" "$TMP_CPP" -- \
  -std=c++17 -DQUIET -DNDEBUG -DNBUILD -fno-exceptions \
  -I"$ROOT_DIR/src" -isysroot "$SDKROOT"
