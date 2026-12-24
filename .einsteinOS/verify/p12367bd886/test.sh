#!/usr/bin/env bash
# Unit p12367bd886: the 21 port-mapped definitions checked by value (Release build), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p12367bd886
./test_port_headers
ctest --output-on-failure
