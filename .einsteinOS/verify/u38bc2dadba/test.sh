#!/usr/bin/env bash
# Unit u38bc2dadba: this unit's tests first, then the whole suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u38bc2dadba"
# every port row names a macro that is defined in the file it names
while IFS=$'\t' read -r _ _ file name; do
    grep -Eq "^[[:space:]]*#[[:space:]]*define[[:space:]]+${name}([[:space:]]|\$)" "${ROOT}/${file}" \
        || { echo "port row: ${name} not defined in ${file}"; exit 1; }
done < "${ROOT}/.einsteinOS/port/u38bc2dadba.tsv"
ctest --output-on-failure -R '^test_u38bc2dadba_'
ctest --output-on-failure
