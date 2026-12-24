#!/usr/bin/env bash
# Unit u16b21b206a (CdrMessageWriter, MessageReceiverState, CdrMessageReader, HeartbeatSubmessage):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u16b21b206a && cd build/u16b21b206a
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
