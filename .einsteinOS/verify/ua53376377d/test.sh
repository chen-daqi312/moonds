#!/usr/bin/env bash
# Unit ua53376377d: the unit's own sentence tests (tests/ua53376377d: port table, ParticipantTestBuild
# [S1]-[S9], ParticipantTestChecks [S1]-[S8]), the makefile sentences of Debug/makefile and
# Release/makefile (tests/u038ed50d19) and the documentation facts (tests/u38bc2dadba), then the suite.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/ua53376377d"
ctest --output-on-failure -R '^test_ua53376377d_'
ctest --output-on-failure -R '^test_(u038ed50d19|u38bc2dadba)_'
ctest --output-on-failure
