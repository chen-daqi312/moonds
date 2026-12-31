#!/usr/bin/env bash
# Unit u2689cc8e8f: the six sentence suites of this unit, then every registered test (no regressions).
set -euo pipefail
cd "$(dirname "$0")/../../../build/u2689cc8e8f"
for t in cdr_message creator_interface creator_impl default_endian data_flags trailing_impls; do
    ./test_u2689cc8e8f_${t}
done
ctest --output-on-failure
