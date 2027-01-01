#!/usr/bin/env bash
# Unit u67e296bcc4 (DomainParticipantSingleton, ParticipantEntityRegistry): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u67e296bcc4" && cd "${ROOT}/build/u67e296bcc4"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
