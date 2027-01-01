#!/usr/bin/env bash
# Unit ubf7365a761 (MessageReceiverInterpreterState, HistoryCache, HistoryCacheSequenceIndex,
# ParticipantEntityRegistry, DomainParticipantSingleton): cmake Release build with gcc.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/ubf7365a761" && cd "${ROOT}/build/ubf7365a761"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
