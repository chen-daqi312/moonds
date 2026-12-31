#!/usr/bin/env bash
# Unit u40d97b1eb6: run the registry/receiver test, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u40d97b1eb6
./test_u40d97b1eb6_port
ctest --output-on-failure
