#!/usr/bin/env bash
# Sentence: The dependency files come next, then ../makefile.defs.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs; ORD=$(order)
check defs_position '[[ "$ORD" == *"objects.mk p.d a.d z.d ../makefile.defs ../makefile.targets " ]]'
finish
