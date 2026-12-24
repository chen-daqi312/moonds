#!/usr/bin/env bash
# Unit ub03743258c: the sentence-by-sentence checks of this unit's four modules, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
bash tests/test_ub03743258c_release_makefile.sh
cd build/ub03743258c
./test_ub03743258c_heartbeat_sentences
./test_ub03743258c_interface_sentences
./test_ub03743258c_state_sentences
ctest --output-on-failure
