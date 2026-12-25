#!/usr/bin/env bash
# Unit u2af07f54c6: 6 theorem suites then full ctest.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u2af07f54c6
./test_u2af07f54c6_types
./test_u2af07f54c6_header_encoding
./test_u2af07f54c6_acknack
./test_u2af07f54c6_gap
./test_u2af07f54c6_heartbeat
./test_u2af07f54c6_data
ctest --output-on-failure
