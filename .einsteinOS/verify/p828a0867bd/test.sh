#!/usr/bin/env bash
# Unit p828a0867bd: run value test and full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p828a0867bd
./test_p828a0867bd_port
ctest --output-on-failure
