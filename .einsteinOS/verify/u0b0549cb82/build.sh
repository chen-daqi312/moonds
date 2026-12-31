#!/usr/bin/env bash
# Unit u0b0549cb82 (HistoryCache, MessageReceiver, DebugBuildMakefile, ReleaseBuildMakefile):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u0b0549cb82 && cd build/u0b0549cb82
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
