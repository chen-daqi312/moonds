#!/usr/bin/env bash
# test.sh — unit uf2f42f4db3 (CDRMessageCreator) smoke test
# Kernel runs this from the repo root after build.sh exits 0.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/uf2f42f4db3"

"$(dirname "$0")/check_port.sh"
"${BUILD_DIR}/smoke_test"

