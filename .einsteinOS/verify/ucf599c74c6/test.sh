#!/usr/bin/env bash
# Unit ucf599c74c6: the sentence-by-sentence checks of this unit's three modules, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
bash tests/test_ucf599c74c6_debug_makefile.sh Debug
cd build/ucf599c74c6
./test_ucf599c74c6_data_sentences
./test_ucf599c74c6_gap_sentences
ctest --output-on-failure
