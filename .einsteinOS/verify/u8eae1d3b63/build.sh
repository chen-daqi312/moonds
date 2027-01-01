#!/usr/bin/env bash
# Unit u8eae1d3b63 (HistoryCache, HistoryCacheSequenceIndex, MessageReceiverInterpreterState,
# ParticipantListenRegistry): build moonds (library + all tests, including tests/u8eae1d3b63/*) with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u8eae1d3b63 && cd build/u8eae1d3b63
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
