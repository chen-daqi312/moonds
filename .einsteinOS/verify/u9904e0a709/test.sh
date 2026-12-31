#!/usr/bin/env bash
# Unit u9904e0a709: this unit's four theory tests (direct builds), then the full ctest suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u9904e0a709"
for t in history_cache history_cache_sequence_index reader_locator stateless_writer; do "./direct_${t}"; done
ctest --output-on-failure
