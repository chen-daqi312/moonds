#!/usr/bin/env bash
# Sentence: `RM` is `rm -rf`.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh
check rm_def 'grep -qx "RM := rm -rf" makefile'
finish
