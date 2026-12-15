#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"
bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)
# Same tests under AddressSanitizer/UBSan, to catch lifetime bugs like the
# dangling StreamingMode the review found.
ASAN="$ROOT/build-asan"
if [ -f "$ASAN/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$ASAN"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then export CXX=/usr/local/corex/bin/clang++; fi
cmake -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON \
  -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake --build "$ASAN" -j"$(nproc)"
(cd "$ASAN" && ctest --output-on-failure)
