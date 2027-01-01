#!/usr/bin/env bash
# [S6] Each source directory is listed once (sort | uniq), and none is lost.
. "$(dirname "$0")/mk.inc"
dirs="$(var PARTICIPANTTEST_SOURCES_DIRS 'PARTICIPANTTEST_SOURCES=x/a.cpp y/b.cpp x/c.cpp y/d.cpp z/e.cpp' MOONDS_LIB_SOURCES=)"
check dedup_nodup     '[ "$(echo $dirs | tr " " "\n" | sort | uniq -d)" = "" ]'
check dedup_complete  '[ "$(echo $dirs)" = "x/ y/ z/" ]'
finish
