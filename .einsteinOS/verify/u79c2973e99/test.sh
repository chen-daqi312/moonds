#!/usr/bin/env bash
# Unit u79c2973e99: this unit's sentence checks (writer, reader, acknack, data), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u79c2973e99
./test_u79c2973e99_writer_sentences
./test_u79c2973e99_reader_sentences
./test_u79c2973e99_acknack_sentences
./test_u79c2973e99_data_sentences
ctest --output-on-failure
