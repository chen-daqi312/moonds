#!/usr/bin/env bash
# Unit u70b2453c2e: cmake Release build.
set -eu
cd "$(dirname "$0")/../../.."
mkdir -p build/u70b2453c2e && cd build/u70b2453c2e
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
