#!/usr/bin/env bash
# Sentence: `all`, `clean`, `dependents` are phony.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
fresh; stubs
check phony_line 'grep -qx ".PHONY: all clean dependents" makefile'
touch all clean dependents
check all_still_runs 'make -n all | grep -q "g++  -o"'
check clean_still_runs 'make -n clean | grep -q "rm -rf"'
check eRTPS_not_phony '! grep -E "^\.PHONY:.*eRTPS" makefile'
finish
