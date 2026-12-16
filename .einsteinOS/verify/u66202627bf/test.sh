#!/usr/bin/env bash
# test.sh — unit u66202627bf (CDRMessageCreator)
# Kernel runs this from the repo root after build.sh exits 0.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/u66202627bf"

# CdrMessageBuffer.lean (S1-S16) + RtpsWireEncoding.lean (H1-H13)
"${BUILD_DIR}/smoke_test"
"${BUILD_DIR}/smoke_test_small"
"${BUILD_DIR}/cdr_message_buffer_test"
"${BUILD_DIR}/rtps_header_encoding_test"

# DataSubmessageAssembly.lean (D1-D15)
"${BUILD_DIR}/data_submessage_test"
"${BUILD_DIR}/data_submessage_test_small"
