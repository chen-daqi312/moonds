#!/usr/bin/env bash
# Unit ue7253632fe (AckNack, Gap, Heartbeat, MessageReceiver): cmake Release build, plus a direct
# g++ build of this unit's four theorem tests against the library sources.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/ue7253632fe" && cd "${ROOT}/build/ue7253632fe"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
for t in acknack gap heartbeat receiver; do
  "${CXX:-g++}" -std=c++14 -pthread -I"${ROOT}/include" -I"${ROOT}/tests" "${ROOT}"/src/rtps/*.cpp \
      "${ROOT}/tests/test_ue7253632fe_${t}_theorems.cpp" -o "direct_${t}"
done
