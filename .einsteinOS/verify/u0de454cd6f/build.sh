#!/usr/bin/env bash
# Unit u0de454cd6f (RtpsMessageTypes, CdrMessage, CdrMessageCreatorInterface, CdrMessageCreatorImpl): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u0de454cd6f" && cd "${ROOT}/build/u0de454cd6f"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
