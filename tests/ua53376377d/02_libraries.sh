#!/usr/bin/env bash
# [S2] The debug binary links the debug RTPS library, the release binary the release library, and both
# link the thread runtime (pthread; the reference's boost_system/boost_thread served its threads).
. "$(dirname "$0")/mk.inc"
dbg="$(var PARTICIPANTTEST_LIBS_DEBUG)"; rel="$(var PARTICIPANTTEST_LIBS)"
check debug_lib     'echo " $dbg " | grep -q " -lmoonds_rtpsd "'
check release_lib   'echo " $rel " | grep -q " -lmoonds_rtps "'
check release_not_d '! echo " $rel " | grep -q " -lmoonds_rtpsd "'
check threads_both  'echo " $dbg " | grep -q " -lpthread " && echo " $rel " | grep -q " -lpthread "'
link="$(M -n ParticipantTest | grep -- ' -o bin/tgt/ParticipantTest')"
check link_debug   'echo "$link" | grep -- "-o bin/tgt/ParticipantTestd " | grep -q -- "-lmoonds_rtpsd"'
check link_release 'echo "$link" | grep -- "-o bin/tgt/ParticipantTest " | grep -q -- "-lmoonds_rtps "'
finish
