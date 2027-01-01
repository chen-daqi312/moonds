#!/usr/bin/env bash
# Unit u602c2a444a: run this unit's per-definition tests, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../../build/u602c2a444a"
ctest --output-on-failure -R '^test_u602c2a444a_'
ctest --output-on-failure
