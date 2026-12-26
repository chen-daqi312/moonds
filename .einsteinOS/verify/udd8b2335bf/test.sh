#!/usr/bin/env bash
# Unit udd8b2335bf: 5 theorem suites (types, header_encoding, acknack, gap, heartbeat) then ctest.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/udd8b2335bf
./test_udd8b2335bf_types
./test_udd8b2335bf_header_encoding
./test_udd8b2335bf_acknack
./test_udd8b2335bf_gap
./test_udd8b2335bf_heartbeat
ctest --output-on-failure
