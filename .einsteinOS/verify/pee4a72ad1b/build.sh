#!/usr/bin/env bash
# Unit pee4a72ad1b: build moonds with gcc+cmake, then compile the port test directly.
# Compiles test_pee4a72ad1b_port with g++ so it does not depend on CMakeLists.txt.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/pee4a72ad1b && cd build/pee4a72ad1b
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
${CXX:-g++} -std=c++14 \
    -I../../include -I../../tests \
    ../../tests/test_pee4a72ad1b_port.cpp \
    -L. -lmoonds_rtps \
    -o test_pee4a72ad1b_port
