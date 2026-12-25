#!/usr/bin/env bash
# Unit p9facbf510a: run the version-macro test and the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p9facbf510a
./test_p9facbf510a_version
ctest --output-on-failure
