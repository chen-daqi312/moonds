#!/usr/bin/env bash
# Unit p8e4eba59ce: build moonds with gcc+cmake (library and every test executable).
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p8e4eba59ce && cd build/p8e4eba59ce
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"

