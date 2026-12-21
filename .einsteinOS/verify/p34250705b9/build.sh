#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root="$(pwd -P)"
# A build/ copied from another checkout carries a CMakeCache bound to that path;
# CMake refuses it, so drop any cache whose source dir is not this tree.
if [ -f build/CMakeCache.txt ]; then
  cached="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' build/CMakeCache.txt)"
  if [ "$cached" != "$root" ]; then rm -rf build; fi
fi
cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer"
cmake --build build -j"$(nproc)"

