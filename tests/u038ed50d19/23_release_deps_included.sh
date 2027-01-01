#!/usr/bin/env bash
# Sentence: Otherwise exactly the non-empty dependency variables are included, in order.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check nonempty_in_order '[ "$(order all | tr " " "\n" | grep -E "\.d$" | tr "\n" " ")" = "p.d a.d z.d " ]'
check empty_skipped '! order all | grep -q "C_DEPS\|CC_DEPS\|CXX_DEPS"'
check six_guards '[ "$(grep -c "^ifneq (\$(strip" makefile)" = 6 ]'
finish
