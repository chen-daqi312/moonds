#!/usr/bin/env bash
# Unit ue7253632fe: run the four theorem tests directly, then the full ctest suite.
set -euo pipefail
cd "$(dirname "$0")/../../../build/ue7253632fe"
for t in acknack gap heartbeat receiver; do "./direct_${t}"; done
ctest --output-on-failure
