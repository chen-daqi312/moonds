#!/usr/bin/env bash
# Unit u0d32789f83 (HistoryCache, ReaderLocator, StatelessWriter, Debug/Release makefiles):
# cmake Release build, plus a direct g++ build of this unit's definition tests.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u0d32789f83" && cd "${ROOT}/build/u0d32789f83"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
"${CXX:-g++}" -std=c++14 -pthread -I"${ROOT}/include" -I"${ROOT}/tests" "${ROOT}"/src/rtps/*.cpp \
    "${ROOT}/tests/test_u0d32789f83_definitions.cpp" "${ROOT}/tests/uf25acd142f_main.cpp" -o direct_definitions
