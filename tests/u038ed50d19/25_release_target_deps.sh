#!/usr/bin/env bash
# Sentence: `eRTPS` depends on `$(OBJS) $(USER_OBJS)`.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check prereqs 'grep -qxF "eRTPS: \$(OBJS) \$(USER_OBJS)" makefile'
rm -f a.o
check rebuilds_when_object_missing 'make -n eRTPS 2>&1 | grep -q "No rule to make target .a.o"'
finish
