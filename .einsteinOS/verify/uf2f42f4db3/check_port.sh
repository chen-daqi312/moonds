#!/usr/bin/env bash
# check_port.sh — unit uf2f42f4db3 port-coverage gate.
# 1. Every SOURCES file of this unit's modules in theory.md has >=1 TSV row.
# 2. Every TSV row has 4 columns and its name is defined in the repo file it names.
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
THEORY="${REPO_ROOT}/.einsteinOS/theory.md"
TSV="${REPO_ROOT}/.einsteinOS/port/uf2f42f4db3.tsv"
MODULES="CdrMessageBuffer.lean RtpsMessageStructures.lean RtpsHeaderEncoding.lean"
fail=0

for mod in ${MODULES}; do
    srcs="$(awk -v m="${mod}" '
        /^## FILE: / { inmod = ($0 ~ ("/" m "$")) }
        inmod && /^SOURCES:/ { sub(/^SOURCES:[ ]*/, ""); print; exit }' "${THEORY}")"
    if [ -z "${srcs}" ]; then echo "PORT: no SOURCES line for ${mod}" >&2; fail=1; continue; fi
    IFS=',' read -ra files <<< "${srcs}"
    for f in "${files[@]}"; do
        f="$(echo "${f}" | xargs)"
        if ! cut -f1 "${TSV}" | grep -qxF "${f}"; then
            echo "PORT: ${mod} source ${f} has no row in $(basename "${TSV}")" >&2; fail=1
        fi
    done
done

n=0
while IFS= read -r line || [ -n "${line}" ]; do
    [ -z "${line}" ] && continue
    n=$((n + 1))
    IFS=$'\t' read -r ref_file ref_name file name extra <<< "${line}"
    if [ -z "${name:-}" ] || [ -n "${extra:-}" ]; then
        echo "PORT: row ${n} does not have 4 tab-separated columns" >&2; fail=1; continue
    fi
    path="${REPO_ROOT}/${file}"
    if [ ! -f "${path}" ]; then echo "PORT: row ${n}: ${file} missing" >&2; fail=1; continue; fi
    esc="$(printf '%s' "${name}" | sed 's/[]\/$*.^[~]/\\&/g')"
    if [[ "${name}" == *::* ]]; then
        re="${esc}[[:space:]]*\\("                                   # out-of-line member definition
    else
        re="((struct|class|enum)[[:space:]]+${esc}\\b|\\}[[:space:]]*${esc}[[:space:]]*;|\\b${esc}[[:space:]]*=)"
    fi
    if ! grep -qE "${re}" "${path}"; then
        echo "PORT: row ${n}: ${name} is not defined in ${file}" >&2; fail=1
    fi
done < "${TSV}"

[ "${fail}" -eq 0 ] && echo "PORT: ${n} rows, all theory sources covered"
exit "${fail}"
