#!/usr/bin/env bash
# Unit p8e4eba59ce: run the port test, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../../build/p8e4eba59ce"
./test_p8e4eba59ce_port
ctest --output-on-failure

