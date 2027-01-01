#!/usr/bin/env bash
# Sentence: `.SECONDARY:` has no prerequisites, so no intermediate file is deleted.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
check secondary_line 'grep -qx "\.SECONDARY:" makefile'
check secondary_in_database 'make -pn 2>/dev/null | grep -qx "\.SECONDARY:"'
finish
