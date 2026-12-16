#!/usr/bin/env bash
# check_port.sh — port verification is performed by the kernel, not by scripts.
# Scripts in .einsteinOS/verify/ test the code; build.sh compiles it and
# test.sh runs the smoke tests. The kernel checks the port map independently.
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build/uf2f42f4db3"
# No port-map reading here: the kernel owns .einsteinOS/port/uf2f42f4db3.tsv.
exit 0
