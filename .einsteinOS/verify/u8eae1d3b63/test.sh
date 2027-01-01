#!/usr/bin/env bash
# Unit u8eae1d3b63: run this unit's per-definition tests, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u8eae1d3b63
ctest --output-on-failure -R '^test_u8eae1d3b63_'
ctest --output-on-failure
