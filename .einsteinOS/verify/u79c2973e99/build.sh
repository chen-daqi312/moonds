#!/usr/bin/env bash
# Unit u79c2973e99 (AckNackSubmessage, CdrMessageReader, CdrMessageWriter, DataSubmessageSerialization):
# configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u79c2973e99 && cd build/u79c2973e99
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
