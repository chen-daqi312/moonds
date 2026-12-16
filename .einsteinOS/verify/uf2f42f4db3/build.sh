#!/usr/bin/env bash
# build.sh — unit uf2f42f4db3 (CDRMessageCreator)
# Kernel runs this from a fresh checkout of the branch; always start clean
# so a stale CMakeCache.txt from a different path never blocks cmake.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/uf2f42f4db3"

# Always wipe first — cmake refuses to reconfigure when CACHEDIR != SRCDIR.
rm -rf "${BUILD_DIR}"
mkdir -p "${BUILD_DIR}"
cd "${BUILD_DIR}"

# Find cmake: check PATH, then known install locations on this machine.
if command -v cmake &>/dev/null; then
    CMAKE_BIN=cmake
elif [ -x /usr/local/bin/cmake ]; then
    CMAKE_BIN=/usr/local/bin/cmake
elif [ -x /usr/bin/cmake ]; then
    CMAKE_BIN=/usr/bin/cmake
else
    echo "cmake not found" >&2; exit 1
fi

"${CMAKE_BIN}" "${REPO_ROOT}" \
    -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_STANDARD=14 \
    -DCMAKE_CXX_FLAGS="-Wall -Wextra" \
    2>&1

"${CMAKE_BIN}" --build . --target moonds_rtps smoke_test moonds_rtps_small smoke_test_small cdr_message_buffer_test rtps_header_encoding_test -- -j"$(nproc)" 2>&1
