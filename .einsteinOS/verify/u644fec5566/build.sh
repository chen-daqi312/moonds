#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2;exit 2;;esac
BUILD="$OUT/build"
mkdir -p "$OUT"
if [ -f "$BUILD/CMakeCache.txt" ];then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ];then rm -rf "$BUILD";fi
fi
CXX_BIN="${CXX:-g++}"
if ! command -v "$CXX_BIN" >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ];then CXX_BIN=/usr/local/corex/bin/clang++;fi
export CXX="$CXX_BIN"
CMAKE_BIN="$(command -v cmake3 2>/dev/null||command -v cmake)"
"$CMAKE_BIN" -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
"$CMAKE_BIN" --build "$BUILD" -j"$(nproc)"
FLAGS="-std=c++17 -I${ROOT}/include -I${ROOT}/tests/adk -Wall -Wextra -Werror"
for t in run_config event_model live_session runner_run_node runner_agent_node runner_agent_node_modes;do
  "$CXX_BIN" $FLAGS "${ROOT}/tests/adk/${t}_test.cc" -o "$BUILD/adk_${t}_test"
done
LINKED="runner_config runner_new runner_agent_node_body runner_run_node_lifecycle runner_entry runner_entry_ext run_config_behavior event_model_behavior live_session_stream runner_import_graph runner_validation_options"
for t in $LINKED;do
  "$CXX_BIN" $FLAGS "${ROOT}/tests/adk/${t}_test.cc" "$BUILD/libmoonds_adk.a" -o "$BUILD/adk_${t}_test"
done
