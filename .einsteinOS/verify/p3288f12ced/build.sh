#!/usr/bin/env bash
# Unit p3288f12ced: build moonds with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p3288f12ced && cd build/p3288f12ced
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
