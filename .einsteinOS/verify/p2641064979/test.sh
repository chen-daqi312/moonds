#!/usr/bin/env bash
# Unit p2641064979: run the port test, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../../build/p2641064979"
./test_p2641064979_port
ctest --output-on-failure
