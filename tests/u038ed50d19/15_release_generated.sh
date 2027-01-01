#!/usr/bin/env bash
# Sentence: The file is generated ("Do not edit").
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh
check generated 'grep -q "Automatically-generated file. Do not edit!" makefile'
finish
