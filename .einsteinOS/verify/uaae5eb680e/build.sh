#!/usr/bin/env bash
# Unit uaae5eb680e: configure and build moonds_rtps (HEARTBEAT, MessageReceiver) and its tests with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/uaae5eb680e && cd build/uaae5eb680e && cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
