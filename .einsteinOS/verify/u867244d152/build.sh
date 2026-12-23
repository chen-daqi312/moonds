#!/usr/bin/env bash
# Unit u867244d152: configure and build moonds_rtps (DATA, GAP) and its tests with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u867244d152 && cd build/u867244d152 && cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
