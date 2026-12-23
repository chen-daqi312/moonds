#!/usr/bin/env bash
# Unit p12367bd886: configure and build moonds_rtps (colors, version, rtps_error_codes headers) and its tests with gcc + cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p12367bd886 && cd build/p12367bd886 && cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
