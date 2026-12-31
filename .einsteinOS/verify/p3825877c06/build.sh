#!/usr/bin/env bash
# Unit p3825877c06 (Endpoint, Participant, RTPSWriter, WriterParams, version macros, Endianness_t):
# cmake Release build of the library and all tests, plus a direct g++ build of this unit's port test.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/p3825877c06" && cd "${ROOT}/build/p3825877c06"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
"${CXX:-g++}" -std=c++14 -pthread -I"${ROOT}/include" -I"${ROOT}/tests" \
    "${ROOT}"/src/rtps/*.cpp "${ROOT}/tests/test_p3825877c06_port.cpp" -o direct_port
