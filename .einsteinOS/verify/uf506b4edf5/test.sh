#!/usr/bin/env bash
# unit uf506b4edf5: run every registered test (release + ASan/UBSan) and the
# uf506 tests by name, then prove the source tree was not modified.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="${MOONDS_OUT_DIR:-$(dirname "$ROOT")/.moonds-out/$(basename "$ROOT")}"
case "$OUT/" in "$ROOT"/*) echo "build dir $OUT is inside $ROOT" >&2;exit 2;;esac
BUILD="$OUT/build"; ASAN="$OUT/build-asan"
UF50="agentregistry_types agentregistry_client agentregistry_factory agentregistry_resolve agent_loader agent_new llmagent_config configurable_agent"
tree_sum(){(cd "$ROOT"&&find . -path ./.git -prune -o -type f -print0|LC_ALL=C sort -z|xargs -0 -r sha1sum|sha1sum|cut -d' ' -f1);}
BEFORE="$(tree_sum)"
bash "$(dirname "$0")/build.sh"
(cd "$BUILD"&&ctest --output-on-failure)
for t in $UF50;do "$BUILD/adk_${t}_test";done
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
AFTER="$(tree_sum)"
if [ "$BEFORE" != "$AFTER" ];then echo "smoke changed source tree" >&2;exit 3;fi
echo "source tree unchanged ($AFTER)"
