#!/bin/sh
# Standalone pure-C build and test suite for the MiniSAT C port (with ASan+UBSan).
set -eu
cd "$(dirname "$0")/.."

mkdir -p build/c-tests

echo "== 1. float-unit check (tests/real_check.c)"
clang -std=c11 -Wall -Wextra -Werror -pedantic -O2 -g \
  -fsanitize=address,undefined -fno-omit-frame-pointer \
  tests/real_check.c c/minisat_real.c -lm -o build/c-tests/real_check
build/c-tests/real_check

echo "== 2. core/simplifier C API & soundness check (tests/api_check.c)"
mkdir -p build/c-tests/obj
for source in c/minisat_*.c; do
  case "$source" in c/minisat_cli.c) continue;; esac
  name=$(basename "$source" .c)
  clang -std=c11 -Wall -Wextra -Werror -pedantic -O2 -g \
    -fsanitize=address,undefined -fno-omit-frame-pointer \
    -c "$source" -o "build/c-tests/obj/$name.o"
done
clang -std=c11 -Wall -Wextra -Werror -pedantic -O2 -g \
  -fsanitize=address,undefined -fno-omit-frame-pointer \
  tests/api_check.c build/c-tests/obj/*.o -lz -lm -o build/c-tests/api_check
build/c-tests/api_check

echo "== 3. CLI builds (release + ASan/UBSan) and CLI check (tests/cli_check.py)"
sh scripts/build_cli.sh
MS_CLI_SANITIZE=1 sh scripts/build_cli.sh
python3 tests/cli_check.py

echo "OK: all pure-C checks passed"
