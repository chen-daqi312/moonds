#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../build/pcc6bc39690"
./direct_participant
ctest --output-on-failure
