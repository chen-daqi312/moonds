#!/usr/bin/env bash
# Unit u038ed50d19: one test per theory sentence (tests/u038ed50d19/NN_*.sh), then the whole suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u038ed50d19"
ctest --output-on-failure -R '^test_u038ed50d19_'
ctest --output-on-failure
