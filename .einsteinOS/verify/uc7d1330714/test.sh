#!/usr/bin/env bash
# Smoke test for unit uc7d1330714 (RunnerEntryExt, PackageVersion,
# StructFieldJsonInfo, TypeSchemaInference, JsonSchemaVendorUpdate;
# internal/runner/runner.go, adk.go, internal/util/util.go,
# internal/jsonschema/infer.go, internal/gen_test.go).
# Each of the five tests below has one named group per "Source semantics"
# sentence of its module (6 + 4 + 4 + 5 + 5 groups) and fails when a check
# fails or the group count differs.
# Every ctest test (earlier units included) runs in Release and then under
# ASan + UBSan.  Each test exits non-zero on any failed CHECK.
# Both build trees live OUTSIDE the source tree (see build.sh), and the smoke
# fails if building or testing changed any file of the verified tree.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
TESTS="adk_runner_entry_ext_sentences_test adk_package_version_sentences_test util_struct_field_json_info_sentences_test jsonschema_type_schema_inference_sentences_test cli_json_schema_vendor_update_test"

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

