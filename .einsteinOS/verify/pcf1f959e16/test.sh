#!/usr/bin/env bash
# test.sh — unit pcf1f959e16 (ERR_CDRMESSAGE_BUFFER_FULL port)
# Kernel runs this from the repo root after build.sh exits 0.
# It tests the code only; the port map is checked by the kernel itself.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/pcf1f959e16"

# --- unit uf2f42f4db3 (prior unit): all prior tests must still pass ---
"${BUILD_DIR}/smoke_test"
"${BUILD_DIR}/smoke_test_small"
"${BUILD_DIR}/cdr_message_buffer_test"
"${BUILD_DIR}/rtps_header_encoding_test"

# --- unit ue443a04c35 (prior unit): DATA submessage tests must still pass ---
"${BUILD_DIR}/data_submessage_test"
"${BUILD_DIR}/data_submessage_test_small"

# --- unit pcf1f959e16: ERR_CDRMESSAGE_BUFFER_FULL macro test ---
"${BUILD_DIR}/rtps_error_codes_test"

