#!/usr/bin/env bash
# [S8] `all` names a target this file defines (ParticipantTest), so `make all` works; it is also the
# default goal. (The reference named the undefined `Participant`.)
. "$(dirname "$0")/mk.inc"
pre="$(M -pn all 2>/dev/null | grep -m1 '^all:' | cut -d: -f2 | xargs)"
check all_prereq_is_defined_target '[ "$pre" = ParticipantTest ]'
check all_defined 'M -q -pn 2>/dev/null | grep -q "^ParticipantTest:"'
check all_runs    'M -n all >/dev/null 2>&1'
check default     '[ "$(M -n 2>&1)" = "$(M -n ParticipantTest 2>&1)" ]'
finish
