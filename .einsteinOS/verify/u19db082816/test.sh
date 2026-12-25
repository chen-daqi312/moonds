#!/usr/bin/env bash
# Unit u19db082816: run sentence tests then full ctest suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u19db082816
./test_u19db082816_acknack_sentences
./test_u19db082816_gap_sentences
./test_u19db082816_heartbeat_sentences
ctest --output-on-failure
