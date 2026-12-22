#!/usr/bin/env bash
# Builds moonds for unit u0f3f17316c (JsonSchemaPatternProperties,
# JsonSchemaPrefixItems, JsonSchemaProperties, JsonValueEquality,
# LlmModelInterface: internal/jsonschema/util.go, llm.go).
# The build tree lives OUTSIDE the source tree, so building and testing never
# change a file of the tree the kernel verified.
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
# Compile the three new test executables for unit u0f3f17316c.
# The base CMakeLists.txt does not register them yet; build them directly
# against the static library that cmake just produced.
# -Wno-unused-function: check.h defines static finish() which some GCC
# versions warn about even when called from main(); suppress only that warning.
CXX_CMD="${CXX:-g++}"
for t in pattern_properties prefix_items properties; do
  "$CXX_CMD" -std=c++17 -O2 -Wall -Wextra -Werror -Wno-unused-function \
    -I"$ROOT/include" -I"$ROOT/tests/jsonschema" \
    "$ROOT/tests/jsonschema/${t}_test.cc" \
    "$BUILD/libmoonds_jsonschema.a" "$BUILD/libmoonds_util.a" \
    -o "$BUILD/jsonschema_${t}_test"
done
