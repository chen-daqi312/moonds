#!/usr/bin/env bash
# Unit u4f6a463312: every port row of .einsteinOS/port/u4f6a463312.tsv has its test; run them, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
rows=$(grep -c . .einsteinOS/port/u4f6a463312.tsv)
tests=$(ls tests/u4f6a463312/[0-9]*.cpp | wc -l)
if [ "$rows" -ne 28 ] || [ "$tests" -ne "$rows" ]; then
  echo "u4f6a463312: $rows port rows, $tests tests (want 28 each)"; exit 1
fi
cd build/u4f6a463312
ctest --output-on-failure -R '^test_u4f6a463312_'
ctest --output-on-failure
