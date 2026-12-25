#!/usr/bin/env bash
# Unit u9efc490542 (CdrMessageBuffer, RtpsHeaderEncoding, RtpsMessageTypes, DataSubmessageSerialization):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u9efc490542 && cd build/u9efc490542
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
