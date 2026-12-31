#!/usr/bin/env bash
# Unit uaeab11ae8e: run this unit's per-definition tests, then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/uaeab11ae8e
ctest --output-on-failure -R '^test_uaeab11ae8e_'
ctest --output-on-failure
