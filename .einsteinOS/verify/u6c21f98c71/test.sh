#!/usr/bin/env bash
# Unit u6c21f98c71: receiver, creator contract, acknack, gap, heartbeat sentences, then full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u6c21f98c71
./test_u6c21f98c71_receiver_sentences
./test_u6c21f98c71_creator_contract_sentences
./test_u6c21f98c71_acknack_sentences
./test_u6c21f98c71_gap_sentences
./test_u6c21f98c71_heartbeat_sentences
ctest --output-on-failure
