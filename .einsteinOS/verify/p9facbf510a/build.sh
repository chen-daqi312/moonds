#!/usr/bin/env bash
# Unit p9facbf510a: configure and build moonds (version.h macros + test) with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p9facbf510a && cd build/p9facbf510a
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
