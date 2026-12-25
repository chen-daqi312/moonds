#!/usr/bin/env bash
# Unit u912dd08698: configure and build with gcc + cmake, Release.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u912dd08698 && cd build/u912dd08698
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
