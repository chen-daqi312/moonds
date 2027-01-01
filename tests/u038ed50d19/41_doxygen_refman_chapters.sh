#!/usr/bin/env bash
# Sentence (DoxygenDocumentationArtifacts.refman_chapters): refman.tex has six chapters,
# the class index appearing twice (hierarchy and annotated list).
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../.." && pwd)"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/t.cpp" <<'CPP'
#include "check.hpp"
#include "moonds/docs/doc_structure.hpp"
using namespace moonds::docs;
int main() {
    const auto ch = refmanChapters();
    CHECK(ch.size() == 6);
    CHECK(occurrences(ch, "Class Index") == 2);
    CHECK(distinctCount(ch) == 5);
    CHECK(ch.front() == "eProsima RTPS Implementation");
    CHECK(ch[1] == "Module Index");
    CHECK(ch.back() == "Class Documentation");
    CHECK(occurrences(ch, "Module Documentation") == 1);
    CHECK(occurrences(ch, "Not A Chapter") == 0);
    DONE();
}
CPP
"${CXX:-g++}" -std=c++14 -Wall -Werror -I"$REPO/include" -I"$REPO/tests" "$T/t.cpp" -o "$T/t"
"$T/t"
