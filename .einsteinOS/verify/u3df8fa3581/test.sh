#!/usr/bin/env bash
# Unit u3df8fa3581: this unit's sentence checks (gap, heartbeat, receiver state, Debug makefile),
# then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
bash tests/test_u3df8fa3581_debug_makefile.sh
cd build/u3df8fa3581
./test_u3df8fa3581_gap_sentences
./test_u3df8fa3581_heartbeat_sentences
./test_u3df8fa3581_state_sentences
ctest --output-on-failure
