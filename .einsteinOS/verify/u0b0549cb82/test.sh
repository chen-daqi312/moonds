#!/usr/bin/env bash
# Unit u0b0549cb82: HistoryCache sentences (25), MessageReceiver sentences (44),
# DebugBuildMakefile sentences (58), ReleaseBuildMakefile sentences (58), then full suite.
# Shell-based makefile tests are registered as ctest entries via CMakeLists.txt with
# absolute ${CMAKE_CURRENT_SOURCE_DIR} paths; ctest below runs them automatically.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$REPO/build/u0b0549cb82"
./test_u0b0549cb82_history_cache_sentences
./test_u0b0549cb82_message_receiver_sentences
bash "$REPO/tests/test_u0b0549cb82_debug_makefile_sentences.sh" Debug
bash "$REPO/tests/test_u0b0549cb82_release_makefile_sentences.sh" Release
ctest --output-on-failure
