#!/usr/bin/env bash
# Sentence: the first rule is `all`, whose only prerequisite is `eRTPS`; the default goal is therefore `all`.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
fresh; stubs
check all_rule_exact 'grep -qx "all: eRTPS" makefile'
first_rule="$(grep -E '^[A-Za-z_.$(][^=]*:([^=]|$)' makefile | grep -v '^\.' | grep -vE '^ifneq|^-include' | head -n1)"
check all_is_first_rule '[ "$first_rule" = "all: eRTPS" ]'
check default_goal_builds_erts 'make -n | grep -q "g++  -o \"eRTPS\""'
check all_has_no_recipe '[ -z "$(awk "/^all: eRTPS/{f=1;next} f&&/^\t/{print} f&&!/^\t/{exit}" makefile)" ]'
finish
