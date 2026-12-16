#!/usr/bin/env bash
# test.sh — unit uf2f42f4db3 (CDRMessageCreator) smoke test
# Kernel runs this from the repo root after build.sh exits 0.
# It tests the code only; the port map is checked by the kernel itself.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/uf2f42f4db3"

"${BUILD_DIR}/smoke_test"
"${BUILD_DIR}/smoke_test_small"
"${BUILD_DIR}/cdr_message_buffer_test"
"${BUILD_DIR}/rtps_header_encoding_test"
