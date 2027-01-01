#!/usr/bin/env bash
# Unit u602c2a444a: every port row must name a definition that exists in the file it points at,
# then run this unit's per-definition tests and the full suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "$ROOT"
bad=0
while IFS=$'\t' read -r reffile refname file name; do
    [ -z "$name" ] && continue
    base="${name##*::}"; base="${base#\~}"
    if [ ! -f "$file" ] || ! grep -qF -- "$base" "$file"; then echo "MISSING: $refname -> $file $name"; bad=1; fi
done < .einsteinOS/port/u602c2a444a.tsv
[ "$bad" -eq 0 ]
cd build/u602c2a444a
ctest --output-on-failure -R '^test_u602c2a444a_'
ctest --output-on-failure
