#!/usr/bin/env bash
# Unit p31b375833d: check the 10 port rows, run one test per row, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tsv=.einsteinOS/port/p31b375833d.tsv
rows=0
while IFS=$'\t' read -r ref name file defn; do
    rows=$((rows + 1))
    grep -qE "^[[:space:]]*(class|struct|enum)[[:space:]]+${defn}\b[^;]*(\{|$)" "$file" \
        || { echo "port row $rows: $defn not defined in $file" >&2; exit 1; }
done < "$tsv"
[ "$rows" -eq 10 ] || { echo "expected 10 port rows, found $rows" >&2; exit 1; }
cd build/p31b375833d
n=$(ctest -N -R '^test_p31b375833d_' | grep -c 'Test #')
[ "$n" -eq 10 ] || { echo "expected 10 p31b375833d tests, found $n" >&2; exit 1; }
ctest --output-on-failure -R '^test_p31b375833d_'
ctest --output-on-failure
