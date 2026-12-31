#!/usr/bin/env bash
# Unit u9281ff1ed4: every port row names a defined identifier, this unit's per-definition tests run,
# then every registered test (no regressions).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
TSV="${ROOT}/.einsteinOS/port/u9281ff1ed4.tsv"
rows=0
while IFS=$'\t' read -r ref_file ref_name file name; do
  [ -z "${ref_file}" ] && continue
  rows=$((rows + 1))
  short="${name##*::}"
  grep -Eq "(^|[^A-Za-z0-9_])~?${short}([^A-Za-z0-9_]|$)" "${ROOT}/${file}" \
    || { echo "port: ${name} not found in ${file}"; exit 1; }
done < "${TSV}"
[ "${rows}" -eq 34 ] || { echo "port: expected 34 rows, found ${rows}"; exit 1; }
cd "${ROOT}/build/u9281ff1ed4"
ctest --output-on-failure --no-tests=error -R '^test_u9281ff1ed4_'
ctest --output-on-failure
