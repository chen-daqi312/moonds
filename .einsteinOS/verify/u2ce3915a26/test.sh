#!/usr/bin/env bash
# Unit u2ce3915a26: the 28 port-definition checks, creator contract and receiver sentences, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u2ce3915a26
./test_u2ce3915a26_port
./test_u2ce3915a26_creator_contract_sentences
./test_u2ce3915a26_receiver_sentences
ctest --output-on-failure
