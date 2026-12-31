#!/usr/bin/env bash
# Unit ub0f13bf4f2 (CdrMessage, CdrMessageCreator, DataSubmessageSerialization):
# cmake Release build, then direct g++ compilation of the three theorem tests.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/ub0f13bf4f2" && cd "${ROOT}/build/ub0f13bf4f2"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
CXX_CMD="${CXX:-g++}"
LIB=("${ROOT}"/src/rtps/*.cpp)
for t in test_ub0f13bf4f2_cdr_message test_ub0f13bf4f2_cdr_message_creator test_ub0f13bf4f2_data_serialization; do
    "${CXX_CMD}" -std=c++14 -I"${ROOT}/include" "${LIB[@]}" "${ROOT}/tests/${t}.cpp" -o "direct_${t}"
done
