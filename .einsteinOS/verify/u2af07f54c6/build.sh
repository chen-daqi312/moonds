#!/usr/bin/env bash
# Unit u2af07f54c6 (RtpsMessageTypes, RtpsHeaderEncoding, AckNackSubmessage,
# GapSubmessage, HeartbeatSubmessage, DataSubmessageSerialization): cmake Release.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u2af07f54c6 && cd build/u2af07f54c6
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
