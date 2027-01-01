#!/usr/bin/env bash
# Unit u4f6a463312: run this unit's per-definition tests, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u4f6a463312
ctest --output-on-failure -R '^test_u4f6a463312_'
ctest --output-on-failure
