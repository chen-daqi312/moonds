#!/usr/bin/env bash
# Unit u38bc2dadba (DoxygenDocumentationArtifacts): cmake Release build of the library and all tests.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u38bc2dadba" && cd "${ROOT}/build/u38bc2dadba"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
