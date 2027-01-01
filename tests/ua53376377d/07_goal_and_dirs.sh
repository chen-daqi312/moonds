#!/usr/bin/env bash
# [S7] The ParticipantTest goal depends on the directory check and both binaries; the directory check
# creates six directories.
. "$(dirname "$0")/mk.inc"
pre="$(M -pn ParticipantTest 2>/dev/null | grep -m1 '^ParticipantTest:' | cut -d: -f2)"
check prereq_check   'echo " $pre " | grep -q " checkParticipantTestDirectories "'
check prereq_debug   'echo " $pre " | grep -q " bin/tgt/ParticipantTestd "'
check prereq_release 'echo " $pre " | grep -q " bin/tgt/ParticipantTest "'
M -s checkParticipantTestDirectories OUTDIR=out
n=0; for d in out out/ParticipantTest out/ParticipantTest/debug out/ParticipantTest/release bin bin/tgt; do [ -d "$d" ] && n=$((n+1)); done
check checkDirs_count '[ "$n" = 6 ]'
check checkDirs_recipe '[ "$(M -pn 2>/dev/null | sed -n "/^checkParticipantTestDirectories:/,/^$/p" | grep -c "mkdir -p")" = 6 ]'
finish
