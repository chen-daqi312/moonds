#!/usr/bin/env bash
# Smoke test for unit u7798a30cbc: jsonschema_test now covers json_pointer.go
# (escapeJSONPointerSegment, unescapeJSONPointerSegment, parseJSONPointer,
# lookupSchemaField, dereferenceJSONPointer, jsonPointerEscaper/Unescaper vars)
# and util.go (equalValue, hashValue, jsonNumber, jsonType, assert, Equal)
# and annotations.go (all methods + standalone merge), plus all prior units'
# tests. Runs Release then ASan+UBSan.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
"$BUILD/jsonschema_test"

ASAN="$ROOT/build-asan"
if [ -f "$ASAN/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$ASAN"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON \
  -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake --build "$ASAN" -j"$(nproc)"
(cd "$ASAN" && ctest --output-on-failure)
"$ASAN/jsonschema_test"

