#!/usr/bin/env bash
# Unit pcc6bc39690 (Endpoint, Participant, RTPSWriter): cmake Release build + a direct g++ build of the test.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/pcc6bc39690" && cd "${ROOT}/build/pcc6bc39690"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
"${CXX:-g++}" -std=c++14 -pthread -I"${ROOT}/include" "${ROOT}"/src/rtps/*.cpp \
    "${ROOT}/tests/test_pcc6bc39690_participant.cpp" -o direct_participant
