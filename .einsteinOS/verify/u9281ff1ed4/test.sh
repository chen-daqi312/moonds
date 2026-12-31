#!/usr/bin/env bash
# Unit u9281ff1ed4: this unit's per-definition tests, then every registered test (no regressions).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u9281ff1ed4"
ctest --output-on-failure --no-tests=error -R '^test_u9281ff1ed4_'
ctest --output-on-failure
