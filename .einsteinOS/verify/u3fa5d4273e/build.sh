#!/usr/bin/env bash
set -euo pipefail
. "$(dirname "$0")/common.sh"
mkdir -p "$OUT"
cmake_cfg "$OUT/build" Release ""
unit_compile "$OUT/build" ""
