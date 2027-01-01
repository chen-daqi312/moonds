#!/usr/bin/env bash
# Unit ua53376377d (DebugMakefile, DoxygenDocumentationArtifacts, ParticipantTestBuild,
# ParticipantTestChecks, ReleaseBuildMakefile): cmake Release build of the library, both
# ParticipantTest variants (bin/<target>/ParticipantTestd and ParticipantTest) and every test.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/ua53376377d" && cd "${ROOT}/build/ua53376377d"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
