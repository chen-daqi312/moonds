#!/usr/bin/env bash
# Unit uad49ca4660: configure and build with gcc + cmake, Release.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/uad49ca4660 && cd build/uad49ca4660
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
