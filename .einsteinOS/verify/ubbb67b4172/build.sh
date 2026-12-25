#!/usr/bin/env bash
# Unit ubbb67b4172 (AckNackSubmessage, GapSubmessage, HeartbeatSubmessage, DataSubmessageSerialization):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/ubbb67b4172 && cd build/ubbb67b4172
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
