#!/usr/bin/env bash
# Unit ubf7365a761: one test per theory sentence plus the port-row check (tests/ubf7365a761/NN_*.cpp),
# then the whole suite so earlier units stay green.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/ubf7365a761"
n=$(ctest -N -R '^test_ubf7365a761_' | grep -c 'Test *#' || true)
[ "$n" -eq 34 ] || { echo "expected 34 ubf7365a761 tests, found $n"; exit 1; }
ctest --output-on-failure -R '^test_ubf7365a761_'
ctest --output-on-failure
