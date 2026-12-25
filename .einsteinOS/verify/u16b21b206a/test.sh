#!/usr/bin/env bash
# Unit u16b21b206a: this unit's sentence checks (writer, state, reader, heartbeat), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u16b21b206a
./test_u16b21b206a_writer_sentences
./test_u16b21b206a_state_sentences
./test_u16b21b206a_reader_sentences
./test_u16b21b206a_heartbeat_sentences
ctest --output-on-failure
