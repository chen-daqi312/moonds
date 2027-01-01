#!/usr/bin/env bash
# Unit u471fb7840c (RtpsMessageTypes, CdrMessageCodec, CdrMessageCreator, CdrMessageCreatorImpl): cmake Release build.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u471fb7840c" && cd "${ROOT}/build/u471fb7840c"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
