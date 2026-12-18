#!/usr/bin/env bash
# Builds moonds for unit u1044db70e8 (SchemaResolution, InstanceValidation, SchemaInference,
# InferenceTestCases: internal/jsonschema resolve.go + infer.go port).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
if [ -f "$BUILD/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$BUILD"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake --build "$BUILD" -j"$(nproc)"
