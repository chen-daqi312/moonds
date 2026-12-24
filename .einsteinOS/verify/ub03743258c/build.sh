#!/usr/bin/env bash
# Unit ub03743258c (HeartbeatSubmessageSerialization, MessageReceiverInterface, MessageReceiverState,
# ReleaseBuildMakefile): configure and build with gcc + cmake, Release configuration.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/ub03743258c && cd build/ub03743258c
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
