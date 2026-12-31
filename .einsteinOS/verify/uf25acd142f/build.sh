#!/usr/bin/env bash
# Unit uf25acd142f (HistoryCache, ReaderLocator, StatelessWriter): cmake Release build + direct g++ builds.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/uf25acd142f" && cd "${ROOT}/build/uf25acd142f"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
for t in history_cache reader_locator stateless_writer; do
    "${CXX:-g++}" -std=c++14 -pthread -I"${ROOT}/include" -I"${ROOT}/tests" "${ROOT}"/src/rtps/*.cpp \
        "${ROOT}/tests/test_uf25acd142f_${t}.cpp" "${ROOT}/tests/uf25acd142f_main.cpp" -o "direct_${t}"
done
