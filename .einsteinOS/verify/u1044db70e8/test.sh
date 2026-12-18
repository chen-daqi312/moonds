#!/usr/bin/env bash
# Smoke test for unit u1044db70e8 (SchemaResolution, InstanceValidation,
# SchemaInference, InferenceTestCases): every ctest test — jsonschema_resolve_test
# (one group per sentence of resolve.go's semantics), jsonschema_infer_test
# (infer.go and the TestForType table), jsonschema_test (instance validation,
# 122 unevaluatedProperties cases) and the earlier units' tests — in Release and
# then under ASan + UBSan. Each test exits non-zero on any failed CHECK.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
"$BUILD/jsonschema_resolve_test"
"$BUILD/jsonschema_infer_test"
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
