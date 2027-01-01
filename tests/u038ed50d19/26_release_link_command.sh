#!/usr/bin/env bash
# Sentence: `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
want='g++  -o "eRTPS" a.o b.o u.o -lm'
check link_command 'recipe eRTPS | grep -qxF -- "$want"'
check gpp_linker 'grep -q "Cross G++ Linker" makefile'
finish
