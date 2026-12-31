#!/usr/bin/env bash
# Unit u0de454cd6f: this unit's per-definition tests, then every registered test (no regressions).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u0de454cd6f"
ctest --output-on-failure --no-tests=error -R '^test_u0de454cd6f_'
ctest --output-on-failure
