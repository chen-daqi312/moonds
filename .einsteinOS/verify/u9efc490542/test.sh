#!/usr/bin/env bash
# Unit u9efc490542: this unit's sentence checks (buffer, types, creator), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u9efc490542
./test_u9efc490542_buffer_sentences
./test_u9efc490542_types_sentences
./test_u9efc490542_creator_sentences
ctest --output-on-failure
