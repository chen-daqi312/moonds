#!/usr/bin/env bash
# Unit u19c0805d6a (CdrMessageBuffer, AckNackSubmessageSerialization): configure and build with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u19c0805d6a && cd build/u19c0805d6a
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
