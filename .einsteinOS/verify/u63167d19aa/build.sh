#!/usr/bin/env bash
# Unit u63167d19aa (AckNackSubmessage, GapSubmessage): configure and build with gcc + cmake, Release.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u63167d19aa && cd build/u63167d19aa
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
