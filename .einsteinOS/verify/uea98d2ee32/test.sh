#!/usr/bin/env bash
# Smoke test for unit uea98d2ee32 (JsonValueEquality, EvaluationAnnotations,
# JsonPointerNavigation, SchemaTypeInference, SchemaObjectModel): every ctest
# test, then each jsonschema test binary directly, in Release and then under
# ASan + UBSan. Each test exits non-zero on any failed CHECK.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
TESTS="jsonschema_util_test jsonschema_annotations_test jsonschema_json_pointer_test
       jsonschema_infer_test jsonschema_resolve_test jsonschema_test"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
for t in $TESTS; do "$BUILD/$t"; done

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
for t in $TESTS; do "$ASAN/$t"; done
