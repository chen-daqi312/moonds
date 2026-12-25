#!/usr/bin/env bash
# Unit u6c21f98c71 (RtpsMessageReceiver, RtpsMessageCreatorContract, AckNackSubmessage, GapSubmessage, HeartbeatSubmessage):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u6c21f98c71 && cd build/u6c21f98c71
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
