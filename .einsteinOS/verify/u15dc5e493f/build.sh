#!/usr/bin/env bash
# Builds moonds for unit u15dc5e493f (TypeKeywordValidation, TypeSchemaInference,
# StructFieldJsonInfo: internal/jsonschema/infer.go, internal/util/util.go,
# internal/jsonschema/validate.go). All unit tests are registered in
# CMakeLists.txt. The build tree lives OUTSIDE the source tree, so building and
# testing never change a file of the tree the kernel verified.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
mkdir -p "$OUT"
if [ -f "$BUILD/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$BUILD"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake --build "$BUILD" -j"$(nproc)"
