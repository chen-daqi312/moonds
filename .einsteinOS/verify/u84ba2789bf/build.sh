#!/usr/bin/env bash
# Unit u84ba2789bf (DataSubmessageSerialization, DebugBuildMakefile, ReleaseBuildMakefile, RtpsMessageTypes):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u84ba2789bf && cd build/u84ba2789bf
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
