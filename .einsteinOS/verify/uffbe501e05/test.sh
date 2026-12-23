#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
TESTS="adk_version_test cli_utils_test cli_copyright_check_test cli_dockerfile_text_test einsteinos_integration_test"
tree_sum() { (cd "$ROOT" && find . -path ./.git -prune -o -type f -print0 | LC_ALL=C sort -z | xargs -0 -r sha1sum | sha1sum | cut -d' ' -f1); }
BEFORE="$(tree_sum)"
bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
for t in $TESTS; do (cd "$BUILD" && "$BUILD/$t"); done
if [ -f "$ASAN/CMakeCache.txt" ]; then home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"; if [ "$home" != "$ROOT" ]; then rm -rf "$ASAN"; fi; fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then export CXX=/usr/local/corex/bin/clang++; fi
cmake -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake --build "$ASAN" -j"$(nproc)"
(cd "$ASAN" && ctest --output-on-failure)
for t in $TESTS; do (cd "$ASAN" && "$ASAN/$t"); done
AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then echo "smoke changed source tree" >&2; exit 3; fi
echo "source tree unchanged by build and test ($AFTER)"
