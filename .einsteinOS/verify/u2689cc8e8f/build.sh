#!/usr/bin/env bash
# Unit u2689cc8e8f (CdrMessage, CdrMessageCreatorInterface, CdrMessageCreatorImpl): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u2689cc8e8f" && cd "${ROOT}/build/u2689cc8e8f"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
