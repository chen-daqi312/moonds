#!/usr/bin/env bash
# Sentence: It includes the compiler dependency files except when cleaning.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check clean_no_deps '! order clean | grep -qE "(p|a|z)\.d"'
check clean_guard 'grep -qxF "ifneq (\$(MAKECMDGOALS),clean)" makefile'
check nonempty_in_order '[ "$(order all | tr " " "\n" | grep -E "\.d$" | tr "\n" " ")" = "p.d a.d z.d " ]'
check empty_skipped '! order all | grep -q "C_DEPS\|CC_DEPS\|CXX_DEPS"'
check six_guards '[ "$(grep -c "^ifneq (\$(strip" makefile)" = 6 ]'
finish
