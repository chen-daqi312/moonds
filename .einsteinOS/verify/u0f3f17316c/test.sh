#!/usr/bin/env bash
# Smoke test for unit u0f3f17316c (JsonSchemaPatternProperties,
# JsonSchemaPrefixItems, JsonSchemaProperties, JsonValueEquality,
# LlmModelInterface). Runs:
#   jsonschema_pattern_properties_test  — 5 groups (§1–§5 of patternProperties)
#   jsonschema_prefix_items_test        — 4 groups (§1–§4 of prefixItems)
#   jsonschema_properties_test          — 6 groups (§1–§6 of properties)
# JsonValueEquality (equality_props_test) and LlmModelInterface (llm_model_test)
# are covered by existing ctest entries from prior units.
# Both build trees live outside the source tree (see build.sh).
# The three new test executables are compiled directly by build.sh (Release)
# and by this script (ASan+UBSan) because the base CMakeLists.txt does not
# register them yet.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
TESTS="jsonschema_pattern_properties_test jsonschema_prefix_items_test
       jsonschema_properties_test"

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
# Compile the three new test executables under ASan+UBSan.
# -Wno-unused-function: suppress false-positive for static finish() in check.h.
CXX_CMD="${CXX:-g++}"
for t in pattern_properties prefix_items properties; do
  "$CXX_CMD" -std=c++17 -g -Wall -Wextra -Werror -Wno-unused-function \
    -fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined \
    -I"$ROOT/include" -I"$ROOT/tests/jsonschema" \
    "$ROOT/tests/jsonschema/${t}_test.cc" \
    "$ASAN/libmoonds_jsonschema.a" "$ASAN/libmoonds_util.a" \
    -o "$ASAN/jsonschema_${t}_test"
done
(cd "$ASAN" && ctest --output-on-failure)
for t in $TESTS; do "$ASAN/$t"; done

AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then
  echo "smoke changed the source tree $ROOT:" >&2
  (cd "$ROOT" && git status --short --ignored) >&2
  exit 3
fi
echo "source tree unchanged by build and test ($AFTER)"
