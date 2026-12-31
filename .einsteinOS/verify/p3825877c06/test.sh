#!/usr/bin/env bash
# Unit p3825877c06: every row of .einsteinOS/port/p3825877c06.tsv names a definition that exists,
# the port test checks each row's behaviour, and the whole ctest suite still passes.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
TSV="${ROOT}/.einsteinOS/port/p3825877c06.tsv"
n=0
while IFS=$'\t' read -r ref_file ref_name file name; do
    [ -z "${ref_file}" ] && continue
    n=$((n + 1))
    [ -f "${ROOT}/${file}" ] || { echo "row ${n}: ${file} missing"; exit 1; }
    grep -Eq "(class|struct|enum)[[:space:]]+${name}\b|#define[[:space:]]+${name}\b" "${ROOT}/${file}" \
        || { echo "row ${n}: ${name} not defined in ${file}"; exit 1; }
done < "${TSV}"
echo "port rows checked: ${n}"
cd "${ROOT}/build/p3825877c06"
./direct_port
ctest --output-on-failure
