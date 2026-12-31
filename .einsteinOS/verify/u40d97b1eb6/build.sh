#!/usr/bin/env bash
# Unit u40d97b1eb6: build moonds with gcc+cmake, then compile the port test.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u40d97b1eb6 && cd build/u40d97b1eb6
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
${CXX:-g++} -std=c++14 -I../../include -I../../tests \
    ../../tests/test_u40d97b1eb6_port.cpp -L. -lmoonds_rtps -lpthread \
    -o test_u40d97b1eb6_port
