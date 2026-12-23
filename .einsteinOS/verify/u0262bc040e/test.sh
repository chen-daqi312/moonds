#!/usr/bin/env bash
# Unit u0262bc040e: run the CDR buffer and ACKNACK tests.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u0262bc040e && ctest --output-on-failure
