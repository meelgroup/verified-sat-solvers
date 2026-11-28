#!/bin/sh
# Static audit of the Isabelle/AutoCorres2 development.
# Checks: no proof escapes in the theories, no leftover diagnostic commands,
# and the generated core.c matches the hash recorded in isabelle/core/README.md.
# Theory status itself is checked in PIDE or by scripts/check_isabelle.sh.
set -eu
cd "$(dirname "$0")/.."

status=0
thys=$(find isabelle/theories isabelle/core isabelle/alloc -name '*.thy' 2>/dev/null | sort)

echo "== theories"
for f in $thys; do
  printf '%6d  %s\n' "$(wc -l < "$f")" "$f"
done

echo "== proof escapes (sorry, oops, axiomatization, quick_and_dirty, skip_proofs)"
if grep -nE '\<(sorry|oops|axiomatization|quick_and_dirty|skip_proofs)\>' $thys; then
  status=1
else
  echo "none"
fi

echo "== leftover diagnostics (ML_val, print_facts, sledgehammer, try0)"
grep -nE '^\s*(ML_val|print_facts|sledgehammer|try0)\>' $thys || echo "none"

echo "== core.c hash"
expected=$(sed -n 's|^isabelle/core/core.c  *\([0-9a-f]\{64\}\)$|\1|p' isabelle/core/README.md)
if [ -f isabelle/core/core.c ]; then
  actual=$(shasum -a 256 isabelle/core/core.c | cut -d' ' -f1)
  if [ "$actual" = "$expected" ]; then echo "ok $actual"; else echo "MISMATCH $actual (expected $expected)"; status=1; fi
else
  echo "missing; regenerate with: sh scripts/autocorres_preprocess.sh isabelle/core/core_all.c.in isabelle/core/core.c"
  status=1
fi

exit $status
