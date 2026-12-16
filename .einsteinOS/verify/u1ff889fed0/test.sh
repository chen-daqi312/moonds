#!/usr/bin/env bash
# Smoke-tests moonds for unit u1ff889fed0 (AgentInvocationModel).
# Two passes:
#   1. Release build — ctest agent_runner_test (exit code gates smoke=pass/fail)
#   2. ASan + UBSan build — same test; catches string lifetime bugs
#      (the original string_view StreamingMode triggered heap-use-after-free here)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"

# --- Release pass ---
bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure -R agent_runner_test)

# --- AddressSanitizer + UBSan pass ---
ASAN="$ROOT/build-asan"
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
(cd "$ASAN" && ctest --output-on-failure -R agent_runner_test)

