#!/usr/bin/env bash
# Unit u038ed50d19 (DebugMakefile, ReleaseBuildMakefile, DoxygenDocumentationArtifacts): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u038ed50d19" && cd "${ROOT}/build/u038ed50d19"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
