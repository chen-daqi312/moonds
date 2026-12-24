#!/usr/bin/env bash
# Unit ucf599c74c6 (DataSubmessageSerialization, GapSubmessageSerialization, DebugBuildMakefile):
# configure and build with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/ucf599c74c6 && cd build/ucf599c74c6
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
