#!/usr/bin/env bash
# Unit u2ce3915a26 (RtpsMessageTypes, CdrMessageBuffer, RtpsHeaderEncoding, RtpsMessageCreatorContract,
# RtpsMessageReceiver): configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u2ce3915a26 && cd build/u2ce3915a26
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
