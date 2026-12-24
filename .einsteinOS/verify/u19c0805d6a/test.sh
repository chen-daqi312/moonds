#!/usr/bin/env bash
# Unit u19c0805d6a: the sentence-by-sentence checks of this unit's two modules, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u19c0805d6a
./test_u19c0805d6a_sentences
ctest --output-on-failure
