#!/usr/bin/env bash
# Unit u829a27061d (HistoryCache): configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u829a27061d && cd build/u829a27061d
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
