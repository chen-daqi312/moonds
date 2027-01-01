#!/usr/bin/env bash
# Sentence: `.PHONY: all clean dependents`.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh
check phony 'grep -qx ".PHONY: all clean dependents" makefile'
finish
