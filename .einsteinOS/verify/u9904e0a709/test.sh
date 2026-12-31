#!/usr/bin/env bash
# Unit u9904e0a709: this unit's four theory tests (direct builds), every port row present, then the full ctest suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u9904e0a709"
for t in history_cache history_cache_sequence_index reader_locator stateless_writer; do "./direct_${t}"; done
fail=0
while IFS=$'\t' read -r _ _ file name; do
    if [[ "${name}" == *::* ]]; then
        grep -q "${name%%::*}::${name##*::}[[:space:]]*(" "${ROOT}/${file}" || { echo "port: ${name} not defined in ${file}"; fail=1; }
    else
        grep -qE "(class|struct) ${name}\b" "${ROOT}/${file}" || { echo "port: ${name} not defined in ${file}"; fail=1; }
    fi
done < "${ROOT}/.einsteinOS/port/u9904e0a709.tsv"
[ "${fail}" -eq 0 ]
ctest --output-on-failure
