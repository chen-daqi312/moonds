#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2;exit 2;;esac
BUILD="$OUT/build"
ASAN="$OUT/build-asan"
UC77="run_config event_model live_session runner_run_node runner_agent_node runner_config runner_new runner_agent_node_body runner_run_node_lifecycle runner_entry runner_entry_ext run_config_behavior event_model_behavior live_session_stream runner_agent_node_modes runner_import_graph runner_validation_options"
LINKED="runner_config runner_new runner_agent_node_body runner_run_node_lifecycle runner_entry runner_entry_ext run_config_behavior event_model_behavior live_session_stream runner_import_graph runner_validation_options"
tree_sum(){(cd "$ROOT"&&find . -path ./.git -prune -o -type f -print0|LC_ALL=C sort -z|xargs -0 -r sha1sum|sha1sum|cut -d' ' -f1);}
BEFORE="$(tree_sum)"
bash "$(dirname "$0")/build.sh"
(cd "$BUILD"&&ctest --output-on-failure)
for t in $UC77;do "$BUILD/adk_${t}_test";done
CXX_BIN="${CXX:-g++}"
if ! command -v "$CXX_BIN" >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ];then CXX_BIN=/usr/local/corex/bin/clang++;fi
export CXX="$CXX_BIN"
CMAKE_BIN="$(command -v cmake3 2>/dev/null||command -v cmake)"
if [ -f "$ASAN/CMakeCache.txt" ];then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ];then rm -rf "$ASAN";fi
fi
SFLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
"$CMAKE_BIN" -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON -DCMAKE_CXX_FLAGS="$SFLAGS"
"$CMAKE_BIN" --build "$ASAN" -j"$(nproc)"
(cd "$ASAN"&&ctest --output-on-failure)
AFLAGS="-std=c++17 -I${ROOT}/include -I${ROOT}/tests/adk -Wall -Wextra -Werror $SFLAGS"
for t in run_config event_model live_session runner_run_node runner_agent_node runner_agent_node_modes;do
  "$CXX_BIN" $AFLAGS "${ROOT}/tests/adk/${t}_test.cc" -o "$ASAN/adk_${t}_test"&&"$ASAN/adk_${t}_test"
done
for t in $LINKED;do
  "$CXX_BIN" $AFLAGS "${ROOT}/tests/adk/${t}_test.cc" "$ASAN/libmoonds_adk.a" -o "$ASAN/adk_${t}_test"&&"$ASAN/adk_${t}_test"
done
AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ];then echo "smoke changed source tree" >&2;exit 3;fi
echo "source tree unchanged ($AFTER)"
