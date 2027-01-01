#!/usr/bin/env bash
# Unit p2641064979: build moonds with gcc+cmake, then compile the port test directly with gcc.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/p2641064979 && cd build/p2641064979
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
${CXX:-g++} -std=c++14 -Wall -Wextra -pthread \
    -I../../include -I../../tests \
    ../../tests/test_p2641064979_port.cpp \
    ../../src/rtps/*.cpp \
    -o test_p2641064979_port
