#!/usr/bin/env bash
# [S3] Both variants compile with one and the same language-standard flag.
. "$(dirname "$0")/mk.inc"
std="$(var PARTICIPANTTEST_STD)"
check std_is_flag   'echo "$std" | grep -qE "^-std=c\+\+[0-9a-z]+$"'
check std_debug     'echo " $(var PARTICIPANTTEST_CFLAGS_DEBUG) " | grep -qF " $std "'
check std_release   'echo " $(var PARTICIPANTTEST_CFLAGS) " | grep -qF " $std "'
cmds="$(M -n ParticipantTest | grep -- ' -c ' | grep 'ParticipantTest.cpp -o')"
check both_compiles '[ "$(echo "$cmds" | grep -cF -- " $std ")" = 2 ]'
finish
