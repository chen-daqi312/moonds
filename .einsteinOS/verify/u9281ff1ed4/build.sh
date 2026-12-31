#!/usr/bin/env bash
# Unit u9281ff1ed4 (AckNack/Gap/Heartbeat submessages, RTPS wire format, CDRMessageCreator impl): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u9281ff1ed4" && cd "${ROOT}/build/u9281ff1ed4"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
