#!/usr/bin/env bash
# Sentence: No other goal has a recipe.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
TAB=$'\t'
check no_rule_for_other 'make -n nothing 2>&1 | grep -q "No rule to make target .nothing"'
check only_link_and_clean_recipes '[ "$(grep -c "^$TAB" makefile)" = 7 ]'
finish
