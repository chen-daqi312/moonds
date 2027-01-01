#!/usr/bin/env bash
# Unit u4f6a463312 (HistoryCache, HistoryCacheSequenceIndex, MessageReceiverInterpreterState, ReaderLocator,
# StatelessWriterReaderLocators): build moonds (library + all tests, including tests/u4f6a463312/*) with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u4f6a463312 && cd build/u4f6a463312
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
