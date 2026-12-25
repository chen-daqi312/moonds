#!/usr/bin/env bash
# Unit u3df8fa3581 (DebugBuildMakefile, GapSubmessage, HeartbeatSubmessage, MessageReceiverState):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u3df8fa3581 && cd build/u3df8fa3581
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
