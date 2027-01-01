#!/usr/bin/env bash
# Port (ua53376377d): every row of .einsteinOS/port/ua53376377d.tsv names a macro that is #defined in
# the file it names, and the four version macros agree with each other (VERSION_STR == "MAJOR.MINOR.RELEA").
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../.." && pwd)"
TSV="$REPO/.einsteinOS/port/ua53376377d.tsv"
rows=0
while IFS=$'\t' read -r ref_file ref_name file name; do
  [ -n "$ref_file" ] || continue
  [ -f "$REPO/$file" ] || { echo "FAIL: $file missing"; exit 1; }
  grep -qE "^#define[[:space:]]+${name}([[:space:]]|$)" "$REPO/$file" || { echo "FAIL: $name not defined in $file"; exit 1; }
  [ "$ref_name" = "$name" ] || { echo "FAIL: $ref_name ported under another name ($name)"; exit 1; }
  rows=$((rows+1))
done < "$TSV"
[ "$rows" -ge 1 ] || { echo "FAIL: empty port table"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/t.cpp" <<'CPP'
#include <cstdio>
#include <cstring>
#include "moonds/version.h"
#define STR2(x) #x
#define STR(x) STR2(x)
int main() {
    const char* composed = STR(VERSION_MAJOR) "." STR(VERSION_MINOR) "." STR(VERSION_RELEA);
    if (std::strcmp(composed, VERSION_STR) != 0) { std::printf("FAIL %s != %s\n", composed, VERSION_STR); return 1; }
    std::printf("all passed\n");
    return 0;
}
CPP
"${CXX:-g++}" -std=c++14 -Wall -Werror -I"$REPO/include" "$T/t.cpp" -o "$T/t"
"$T/t"
