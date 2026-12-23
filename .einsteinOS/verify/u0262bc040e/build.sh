#!/usr/bin/env bash
# Unit u0262bc040e: configure and build moonds_rtps and its tests with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u0262bc040e && cd build/u0262bc040e && cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
