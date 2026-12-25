#!/usr/bin/env bash
# Unit p3288f12ced: run the writer/locator behaviour test, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p3288f12ced
./test_p3288f12ced_port
ctest --output-on-failure
