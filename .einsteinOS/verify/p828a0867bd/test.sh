#!/usr/bin/env bash
# Unit p828a0867bd: check 22 port rows, run value test, full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
root="$PWD"
rows=0
while IFS=$'\t' read -r rf rn f nm; do
  [ -z "$rf" ]&&continue
  rows=$((rows+1))
  [ "$rn" = "$nm" ]||{ echo "row $rows: $rn mapped to $nm";exit 1;}
  grep -Eq "(#define[[:space:]]+$nm\b|\b(enum|struct|class|using|typedef)[^;]*\b$nm\b)" "$root/$f"||{ echo "row $rows: $nm not in $f";exit 1;}
done < "$root/.einsteinOS/port/p828a0867bd.tsv"
[ "$rows" -eq 22 ]||{ echo "port table has $rows rows, want 22";exit 1;}
cd build/p828a0867bd
./test_p828a0867bd_port
ctest --output-on-failure
