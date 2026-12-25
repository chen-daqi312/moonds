#!/usr/bin/env bash
# Unit u912dd08698: 4 theory-module sentence checks then full ctest.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$REPO/build/u912dd08698"
./test_u912dd08698_buffer_sentences
./test_u912dd08698_acknack_sentences
./test_u912dd08698_data_sentences
bash "$REPO/tests/test_u912dd08698_debug_makefile.sh" Debug
ctest --output-on-failure
