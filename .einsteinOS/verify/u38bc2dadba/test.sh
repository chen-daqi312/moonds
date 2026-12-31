#!/usr/bin/env bash
# Unit u38bc2dadba (DoxygenDocumentationArtifacts): one test per theory sentence
# (tests/u38bc2dadba/NN_*.cpp), then the whole suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u38bc2dadba"
ctest --output-on-failure -R '^test_u38bc2dadba_'
ctest --output-on-failure
