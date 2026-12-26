#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p03745736ad
./test_p03745736ad_port
ctest --output-on-failure
