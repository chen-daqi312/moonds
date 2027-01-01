#!/usr/bin/env bash
# [S9] clean removes every object and dependency file and keeps every other file; dependency files
# are included only when the goal is not clean.
. "$(dirname "$0")/mk.inc"
M -s checkParticipantTestDirectories
objs="$(var ALL_OBJS_DEBUG) $(var ALL_OBJS)"
for o in $objs; do touch "$o" "${o%.o}.d"; done
touch keep.txt bin/tgt/ParticipantTest
M -s clean
left=0; for o in $objs; do [ -e "$o" ] || [ -e "${o%.o}.d" ] && left=$((left+1)); done
check clean_removes '[ "$left" = 0 ]'
check clean_keeps   '[ -e keep.txt ] && [ -e bin/tgt/ParticipantTest ] && [ -e ParticipantTest.cpp ]'
# A poisoned dependency file: read by any other goal, never by clean.
echo '$(error dependency file read)' > output/ParticipantTest/debug/ParticipantTest.cpp.d
check includeDeps_clean    'M -s clean >/dev/null 2>&1'
echo '$(error dependency file read)' > output/ParticipantTest/debug/ParticipantTest.cpp.d
check includeDeps_otherwise '! M -n ParticipantTest >/dev/null 2>&1'
finish
