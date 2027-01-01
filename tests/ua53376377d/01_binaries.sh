#!/usr/bin/env bash
# [S1] The debug binary is bin/<target>/ParticipantTestd, the release binary bin/<target>/ParticipantTest,
# and they are two different files; both run the smoke test successfully.
. "$(dirname "$0")/mk.inc"
check binary_spec_debug   '[ "$(var PARTICIPANTTEST_TARGET_DEBUG)" = "bin/tgt/ParticipantTestd" ]'
check binary_spec_release '[ "$(var PARTICIPANTTEST_TARGET)" = "bin/tgt/ParticipantTest" ]'
check binary_distinct     '[ "$(var PARTICIPANTTEST_TARGET_DEBUG)" != "$(var PARTICIPANTTEST_TARGET)" ]'
M -j"$(nproc)" -s ParticipantTest >build.log 2>&1 || { cat build.log; echo "FAIL build"; exit 1; }
check debug_built   '[ -x bin/tgt/ParticipantTestd ]'
check release_built '[ -x bin/tgt/ParticipantTest ]'
check debug_runs    './bin/tgt/ParticipantTestd >/dev/null'
check release_runs  './bin/tgt/ParticipantTest >/dev/null'
check files_differ  '! cmp -s bin/tgt/ParticipantTestd bin/tgt/ParticipantTest'
# The CMake build puts both under its own bin/<target> as well.
if [ -n "${MOONDS_BIN:-}" ]; then
  check cmake_debug   '[ -x "$MOONDS_BIN/ParticipantTestd" ]'
  check cmake_release '[ -x "$MOONDS_BIN/ParticipantTest" ]'
fi
finish
