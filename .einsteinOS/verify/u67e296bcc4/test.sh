#!/usr/bin/env bash
# Unit u67e296bcc4: one test per theory sentence (tests/u67e296bcc4/NN_*.cpp), then the whole suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u67e296bcc4"
ctest --output-on-failure -R '^test_u67e296bcc4_'
ctest --output-on-failure
