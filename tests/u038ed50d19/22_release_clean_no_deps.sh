#!/usr/bin/env bash
# Sentence: No dependency file is included when the goal is `clean`.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check clean_no_deps '! order clean | grep -qE "(p|a|z)\.d"'
check clean_guard 'grep -qxF "ifneq (\$(MAKECMDGOALS),clean)" makefile'
finish
