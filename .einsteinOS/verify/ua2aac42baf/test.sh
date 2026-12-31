#!/usr/bin/env bash
# Unit ua2aac42baf: run the 29-definition port test, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/ua2aac42baf
./test_ua2aac42baf_port
ctest --output-on-failure
