#!/usr/bin/env bash
# Unit p9facbf510a: port table check (every macro defined in its file),
# then the per-macro test, then the full ctest suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tsv=.einsteinOS/port/p9facbf510a.tsv
n=0
while IFS=$'\t' read -r ref_file ref_name file name; do
  [ -n "$ref_file" ] || continue
  grep -qE "^[[:space:]]*#[[:space:]]*define[[:space:]]+${name}([[:space:]]|\(|$)" "$file" \
    || { echo "port: $name not defined in $file"; exit 1; }
  n=$((n + 1))
done < "$tsv"
[ "$n" -eq 4 ] || { echo "port: expected 4 lines, found $n"; exit 1; }
cd build/p9facbf510a
./test_p9facbf510a_version
ctest --output-on-failure
