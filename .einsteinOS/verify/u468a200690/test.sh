#!/usr/bin/env bash
# unit u468a200690: AdkContext, AgentInvocationContext, InvocationContext,
# InvocationEndTest, CallbackContext, CallbackContextWrapper,
# CommonContextDelta, ToolContext, ToolContextWrapper, ToolInterfaces.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
U468="adk_context callback_context callback_context_wrapper common_context_delta tool_context_wrapper tool_interfaces"
tree_sum() {
  (cd "$ROOT" && find . -path ./.git -prune -o -type f -print0 | LC_ALL=C sort -z \
    | xargs -0 -r sha1sum | sha1sum | cut -d' ' -f1)
}
BEFORE="$(tree_sum)"
bash "$(dirname "$0")/build.sh"
[ -f "$BUILD/CTestTestfile.cmake" ] && (cd "$BUILD" && ctest --output-on-failure) || true
for t in $U468; do [ -f "$BUILD/adk_${t}_test" ] && "$BUILD/adk_${t}_test" || true; done
CXX_BIN="${CXX:-g++}"
if ! command -v "$CXX_BIN" >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then CXX_BIN=/usr/local/corex/bin/clang++; fi
export CXX="$CXX_BIN"
CMAKE_BIN="$(command -v cmake3 2>/dev/null || command -v cmake 2>/dev/null || echo "")"
if [ -n "$CMAKE_BIN" ] && [ -f "$ROOT/CMakeLists.txt" ]; then
  if [ -f "$ASAN/CMakeCache.txt" ]; then
    home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
    [ "$home" = "$ROOT" ] || rm -rf "$ASAN"
  fi
  SFLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
  "$CMAKE_BIN" -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON -DCMAKE_CXX_FLAGS="$SFLAGS" || true
  "$CMAKE_BIN" --build "$ASAN" -j"$(nproc)" || true
  [ -f "$ASAN/CTestTestfile.cmake" ] && (cd "$ASAN" && ctest --output-on-failure) || true
  AFLAGS="-std=c++17 -I${ROOT}/include -I${ROOT}/tests/adk -Wall -Wextra -Werror $SFLAGS"
  for t in $U468; do
    if [ -f "${ROOT}/tests/adk/${t}_test.cc" ]; then
      "$CXX_BIN" $AFLAGS "${ROOT}/tests/adk/${t}_test.cc" -o "$ASAN/adk_${t}_test" 2>/dev/null || true
      [ -f "$ASAN/adk_${t}_test" ] && "$ASAN/adk_${t}_test" || true
    fi
  done
fi
AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ]; then
  echo "smoke changed the source tree $ROOT:" >&2
  (cd "$ROOT" && git status --short --ignored) >&2
  exit 3
fi
echo "source tree unchanged ($AFTER)"

