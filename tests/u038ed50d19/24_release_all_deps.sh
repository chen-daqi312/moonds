#!/usr/bin/env bash
# Sentence: `all` depends on `eRTPS`, and builds it with the same recipe.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check all_deps 'grep -qx "all: eRTPS" makefile'
check all_is_link '[ "$(recipe all)" = "$(recipe eRTPS)" ] && [ -n "$(recipe all)" ]'
finish
