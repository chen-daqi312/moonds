#!/usr/bin/env bash
# Builds moonds for unit u1ff889fed0 (AgentInvocationModel).
# Validates:
#   - StreamingMode owns its string (std::string, not string_view)
#   - NewInvocationID is a plain host function (no __global__ CUDA kernel)
#   - agent_runner_test exits non-zero on any CHECK failure
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
if [ -f "$BUILD/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$BUILD/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then
    echo "build.sh: discarding stale build dir (cache made for '$home')" >&2
    rm -rf "$BUILD"
  fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$BUILD" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON
cmake --build "$BUILD" -j"$(nproc)"

