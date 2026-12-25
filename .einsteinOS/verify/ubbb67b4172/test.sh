#!/usr/bin/env bash
# Unit ubbb67b4172: every port-map line names a definition present in its file, the four
# submessage theorem tests, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
fail=0
while IFS=$'\t' read -r rf rn f n; do
  s="${n##*::}"; c="${n%%::*}"
  if [ "$s" = "$n" ]; then pat="(class|struct)[[:space:]]+$n([^A-Za-z0-9_]|$)"; else pat="$c::$s\("; fi
  if grep -qE "$pat" "$f"; then echo "port ok: $f $n"; else echo "port MISSING: $f $n"; fail=1; fi
done < .einsteinOS/port/ubbb67b4172.tsv
[ "$(wc -l < .einsteinOS/port/ubbb67b4172.tsv)" -eq 9 ] || { echo "port map must list 9 definitions"; fail=1; }
[ "$fail" -eq 0 ]
cd build/ubbb67b4172
./test_ubbb67b4172_acknack
./test_ubbb67b4172_gap
./test_ubbb67b4172_heartbeat
./test_ubbb67b4172_data
ctest --output-on-failure
