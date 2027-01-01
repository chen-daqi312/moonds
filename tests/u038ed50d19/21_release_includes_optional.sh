#!/usr/bin/env bash
# Sentence: All includes are optional (`-include`): missing files are skipped.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh
check no_bare_include '! grep -qE "^include " makefile'
check missing_files_skipped 'make -n >/dev/null 2>&1'
stubs
rm -f sources.mk
check one_missing_skipped 'make -n >/dev/null 2>&1 && ! order | grep -q "^sources.mk"'
finish
