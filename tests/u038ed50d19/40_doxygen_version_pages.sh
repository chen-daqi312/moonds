#!/usr/bin/env bash
# Sentences (DoxygenDocumentationArtifacts § Version): VERSION_STR is major.minor.release;
# the pages show the same version as the version header; the version is 0.0.1 (pre-1.0);
# every page shows project "eProsima RTPS", version 0.0.1.
# The four macros are the port counterparts listed in .einsteinOS/port/u038ed50d19.tsv.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../.." && pwd)"
# every tsv line names a macro that its target file defines
while IFS=$'\t' read -r _ _ file name; do
  grep -qE "^#define[[:space:]]+${name}([[:space:]]|$)" "$REPO/$file" || { echo "FAIL: $name not defined in $file"; exit 1; }
done < "$REPO/.einsteinOS/port/u038ed50d19.tsv"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/t.cpp" <<'CPP'
#include <cstring>
#include "check.hpp"
#include "moonds/version.h"
#include "moonds/docs/doc_facts.hpp"
using namespace moonds::docs;
static_assert(VERSION_MAJOR == 0 && VERSION_MINOR == 0 && VERSION_RELEA == 1, "version is 0.0.1");
static_assert(VERSION_MAJOR < 1, "pre-1.0");
int main() {
    CHECK(std::string(VERSION_STR) == "0.0.1");
    CHECK(versionFromParts() == VERSION_STR);            // versionStr_eq
    CHECK(std::strcmp(kProjectNumber, VERSION_STR) == 0); // projectNumber_eq
    CHECK(std::string(kProjectName) == "eProsima RTPS");
    size_t n = 0;
    for (const auto& p : kPageHeaders) {                 // every_page_same_project
        CHECK(std::string(p.projectName) == kProjectName);
        CHECK(std::string(p.projectNumber) == VERSION_STR);
        ++n;
    }
    CHECK(n > 0);
    DONE();
}
CPP
"${CXX:-g++}" -std=c++14 -Wall -Werror -I"$REPO/include" -I"$REPO/tests" "$T/t.cpp" -o "$T/t"
"$T/t"
