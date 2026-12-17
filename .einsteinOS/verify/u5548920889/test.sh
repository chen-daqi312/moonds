#!/usr/bin/env bash
# Smoke test for unit u5548920889: every ctest test (jsonschema_test runs the
# 40 unevaluatedProperties groups / 122 cases plus per-definition checks of the
# schema.go and validate.go port, and the earlier units' tests), in Release and
# then under ASan + UBSan. Each test exits non-zero on any failed CHECK.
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
