#!/usr/bin/env bash
# Sentence: ../makefile.init is included first.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs; ORD=$(order)
check init_first '[[ "$ORD" == "../makefile.init sources.mk "* ]]'
finish
