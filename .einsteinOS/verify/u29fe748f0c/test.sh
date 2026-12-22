#!/usr/bin/env bash
# Smoke test for unit u29fe748f0c. Runs every ctest entry (Release and
# ASan+UBSan) and, by name, the three tests of this unit's modules:
#   jsonschema_required_properties_test        — RequiredProperties §1–§5
#   jsonschema_schema_reference_resolution_test — SchemaReferenceResolution
#   adk_session_store_test                      — SessionStore (session.go)
# Fails if building or testing changed any file of the source tree.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
TESTS="jsonschema_required_properties_test jsonschema_schema_reference_resolution_test
       adk_session_store_test"

tree_sum() {
  (cd "$ROOT" && find . -path ./.git -prune -o -type f -print0 | LC_ALL=C sort -z \
    | xargs -0 -r sha1sum | sha1sum | cut -d' ' -f1)
}
BEFORE="$(tree_sum)"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
for t in $TESTS; do "$BUILD/$t"; done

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

AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then
  echo "smoke changed the source tree $ROOT:" >&2
  (cd "$ROOT" && git status --short --ignored) >&2
  exit 3
fi
echo "source tree unchanged by build and test ($AFTER)"
