#!/usr/bin/env bash
# Smoke test for unit u1044db70e8 (SchemaResolution, InstanceValidation,
# SchemaInference, InferenceTestCases): every ctest test — jsonschema_resolve_test
# (one group per sentence of resolve.go's semantics), jsonschema_infer_test
# (infer.go and the TestForType table), jsonschema_test (instance validation,
# 122 unevaluatedProperties cases) and the earlier units' tests — in Release and
# then under ASan + UBSan. Each test exits non-zero on any failed CHECK.
# Both build trees live outside the source tree (see build.sh), so ctest's
# Testing/Temporary files never land in the tree the kernel verified.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"

# Fingerprint of every file in the tree (tracked, untracked and ignored, .git
# excluded); the smoke fails if building or testing changed any of them.
tree_sum() {
  (cd "$ROOT" && find . -path ./.git -prune -o -type f -print0 | LC_ALL=C sort -z \
    | xargs -0 -r sha1sum | sha1sum | cut -d' ' -f1)
}
BEFORE="$(tree_sum)"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
"$BUILD/jsonschema_resolve_test"
"$BUILD/jsonschema_infer_test"
"$BUILD/jsonschema_test"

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

AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then
  echo "smoke changed the source tree $ROOT:" >&2
  (cd "$ROOT" && git status --short --ignored) >&2
  exit 3
fi
echo "source tree unchanged by build and test ($AFTER)"
