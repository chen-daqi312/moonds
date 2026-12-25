#!/usr/bin/env bash
# Unit ubbb67b4172: the four submessage theorem tests (AckNack, Gap, Heartbeat, Data), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/ubbb67b4172
./test_ubbb67b4172_acknack
./test_ubbb67b4172_gap
./test_ubbb67b4172_heartbeat
./test_ubbb67b4172_data
ctest --output-on-failure
