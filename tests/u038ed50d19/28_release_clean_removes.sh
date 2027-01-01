#!/usr/bin/env bash
# Sentence: `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors.
CONFIG=Release; . "$(dirname "$0")/lib.inc"
fresh; stubs
TAB=$'\t'
want1="${TAB}-\$(RM) \$(C++_DEPS)\$(OBJS)\$(C_DEPS)\$(CC_DEPS)\$(CPP_DEPS)\$(EXECUTABLES)\$(CXX_DEPS)\$(C_UPPER_DEPS) eRTPS"
want2="${TAB}-@echo ' '"
check clean_recipe 'grep -qxF -- "$want1" makefile'
check ignore_errors 'grep -qxF -- "$want2" makefile'
touch eRTPS
check clean_removes 'make clean "C++_DEPS=" CPP_DEPS= C_UPPER_DEPS= >/dev/null 2>&1; [ ! -e a.o ] && [ ! -e b.o ] && [ ! -e eRTPS ]'
finish
