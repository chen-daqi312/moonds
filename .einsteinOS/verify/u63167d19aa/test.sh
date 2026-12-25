#!/usr/bin/env bash
# Unit u63167d19aa: this unit's sentence checks (acknack, gap), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u63167d19aa
./test_u63167d19aa_acknack_sentences
./test_u63167d19aa_gap_sentences
ctest --output-on-failure
