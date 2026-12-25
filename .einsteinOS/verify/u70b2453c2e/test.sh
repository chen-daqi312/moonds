#!/usr/bin/env bash
# Unit u70b2453c2e: 3 theory-sentence suites + ctest.
set -eu
cd "$(dirname "$0")/../../.."
cd build/u70b2453c2e
./test_u70b2453c2e_cdr_sentences
./test_u70b2453c2e_creator_sentences
./test_u70b2453c2e_receiver_sentences
ctest --output-on-failure
