#!/usr/bin/env bash
# Unit p31b375833d: build moonds (library + all tests, including tests/p31b375833d/*) with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p31b375833d && cd build/p31b375833d
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
