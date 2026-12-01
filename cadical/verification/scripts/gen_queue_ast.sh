#!/bin/sh
set -eu

OUT="$1"
CPP2V="${CPP2V:-cpp2v}"
SDKROOT="${SDKROOT:-$(xcrun --show-sdk-path)}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/../.." && pwd)"

"$CPP2V" --no-templates -o "$OUT" "$ROOT_DIR/src/queue_search.hpp" -- \
  -x c++ -std=c++17 -DQUIET -DNDEBUG -DNBUILD -fno-exceptions \
  -I"$ROOT_DIR/src" -isysroot "$SDKROOT"
