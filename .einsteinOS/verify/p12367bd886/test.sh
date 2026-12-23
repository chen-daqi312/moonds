#!/usr/bin/env bash
# Unit p12367bd886: run all tests including port header verification.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p12367bd886 && ctest --output-on-failure
