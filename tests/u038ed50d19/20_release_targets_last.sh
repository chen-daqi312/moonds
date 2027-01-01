#!/usr/bin/env bash
# Sentence: ../makefile.targets is included last.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs; ORD=$(order)
check targets_last '[[ "$ORD" == *"../makefile.targets " ]] && [ "$(tail -n1 makefile)" = "-include ../makefile.targets" ]'
finish
