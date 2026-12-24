#!/usr/bin/env bash
# Unit u84ba2789bf: the sentence-by-sentence checks of this unit's four modules, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
bash tests/test_u84ba2789bf_makefiles.sh
cd build/u84ba2789bf
./test_u84ba2789bf_types_sentences
./test_u84ba2789bf_data_sentences
ctest --output-on-failure
