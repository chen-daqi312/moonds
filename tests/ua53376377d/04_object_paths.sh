#!/usr/bin/env bash
# [S4] Each source maps to one object per variant at <outdir>/ParticipantTest/<variant>/<file name>.o;
# debug and release objects never collide, and distinct file names give distinct objects.
. "$(dirname "$0")/mk.inc"
check objPath_example '[ "$(var PARTICIPANTTEST_OBJS_DEBUG)" = "./output/ParticipantTest/debug/ParticipantTest.cpp.o" ]'
check objPath_release '[ "$(var PARTICIPANTTEST_OBJS)" = "./output/ParticipantTest/release/ParticipantTest.cpp.o" ]'
S='PARTICIPANTTEST_SOURCES=a/x.cpp b/y.cpp c/z.cpp'
d="$(var PARTICIPANTTEST_OBJS_DEBUG "$S" OUTDIR=o)"; r="$(var PARTICIPANTTEST_OBJS "$S" OUTDIR=o)"
check one_per_source '[ "$(echo $d | wc -w)" = 3 ] && [ "$(echo $r | wc -w)" = 3 ]'
check injective      '[ "$(echo $d | tr " " "\n" | sort -u | wc -l)" = 3 ]'
check no_collision   '[ -z "$(comm -12 <(echo $d | tr " " "\n" | sort) <(echo $r | tr " " "\n" | sort))" ]'
finish
