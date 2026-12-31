#!/usr/bin/env bash
# Unit u9904e0a709 (HistoryCache, HistoryCacheSequenceIndex, ReaderLocator, StatelessWriterReaderLocators):
# cmake Release build of the library and every test, plus a direct g++ build of this unit's four tests.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
OUT="${ROOT}/build/u9904e0a709"
mkdir -p "${OUT}" && cd "${OUT}"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
for t in history_cache history_cache_sequence_index reader_locator stateless_writer; do
    "${CXX:-g++}" -std=c++14 -Wall -Wextra -pthread -I"${ROOT}/include" -I"${ROOT}/tests" "${ROOT}"/src/rtps/*.cpp \
        "${ROOT}/tests/test_u9904e0a709_${t}.cpp" "${ROOT}/tests/uf25acd142f_main.cpp" -o "direct_${t}"
done
