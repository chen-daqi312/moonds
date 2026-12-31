#!/usr/bin/env bash
# Unit u0de454cd6f: every port row names a definition that exists in the file it points at, then this unit's
# per-definition tests, then every registered test (no regressions).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
TSV="${ROOT}/.einsteinOS/port/u0de454cd6f.tsv"
while IFS=$'\t' read -r reffile refname file name; do
    [ -z "${reffile}" ] && continue
    last="${name##*::}"
    grep -qF -- "${last}" "${ROOT}/${file}" || { echo "port row not defined: ${refname} -> ${file} ${name}"; exit 1; }
done < "${TSV}"
cd "${ROOT}/build/u0de454cd6f"
ctest --output-on-failure -R '^test_u0de454cd6f_'
ctest --output-on-failure
