#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../build/u0d32789f83"
./direct_definitions
ctest --output-on-failure
