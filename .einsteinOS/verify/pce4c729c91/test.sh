#!/usr/bin/env bash
# test.sh — unit pce4c729c91 (ERR_CDRMESSAGE_BUFFER_FULL port)
# Kernel runs this from the repo root after build.sh exits 0.
# It tests the code only; the port map is checked by the kernel itself.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/pce4c729c91"

# --- prior units: all tests must still pass ---
"${BUILD_DIR}/smoke_test"
"${BUILD_DIR}/smoke_test_small"
"${BUILD_DIR}/cdr_message_buffer_test"
"${BUILD_DIR}/rtps_header_encoding_test"
"${BUILD_DIR}/data_submessage_test"
"${BUILD_DIR}/data_submessage_test_small"

# --- unit pce4c729c91: ERR_CDRMESSAGE_BUFFER_FULL macro test ---
"${BUILD_DIR}/rtps_error_codes_test"

