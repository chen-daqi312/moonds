#!/usr/bin/env bash
# Sentence: It links every object into the executable `eRTPS` with g++.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
want='g++  -o "eRTPS" a.o b.o u.o -lm'
check link_command 'recipe eRTPS | grep -qxF -- "$want"'
check gpp_linker 'grep -q "Cross G++ Linker" makefile'
check all_is_link '[ "$(recipe all)" = "$(recipe eRTPS)" ]'
finish
