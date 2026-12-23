#!/usr/bin/env bash
# unit u468a200690: configure and build the whole tree (every earlier unit's
# targets included), then compile each of this unit's tests stand-alone
# against the headers, so a test cannot pass only through CMake flags.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2; exit 2;; esac
BUILD="$OUT/build"
mkdir -p "$OUT"
if [ -f "$BUILD/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$BUILD"; fi
fi
CXX_BIN="${CXX:-g++}"
if ! command -v "$CXX_BIN" >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then CXX_BIN=/usr/local/corex/bin/clang++; fi
export CXX="$CXX_BIN"
CMAKE_BIN="$(command -v cmake3 2>/dev/null || command -v cmake)"
"$CMAKE_BIN" -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
"$CMAKE_BIN" --build "$BUILD" -j"$(nproc)"
FLAGS="-std=c++17 -pthread -I${ROOT}/include -I${ROOT}/tests/adk -Wall -Wextra -Werror"
U468="adk_context agent_invocation_context invocation_context_iface invocation_end common_context_delta callback_context callback_context_wrapper tool_context_wrapper tool_context tool_interfaces"
for t in $U468; do
  "$CXX_BIN" $FLAGS "${ROOT}/tests/adk/${t}_test.cc" -o "$BUILD/adk_${t}_standalone"
done
