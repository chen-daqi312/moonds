#!/usr/bin/env bash
# Unit u867244d152: run the CDR, ACKNACK, DATA, GAP and Debug/makefile tests.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/u867244d152 && ctest --output-on-failure
