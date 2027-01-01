#!/usr/bin/env bash
# Sentence: `clean` removes the objects and `eRTPS`.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
fresh; stubs
check no_prereqs 'grep -qx "clean:" makefile'
check clean_command 'grep -qxF "	-\$(RM) \$(C++_DEPS)\$(OBJS)\$(C_DEPS)\$(CC_DEPS)\$(CPP_DEPS)\$(EXECUTABLES)\$(CXX_DEPS)\$(C_UPPER_DEPS) eRTPS" makefile'
check two_recipe_lines '[ "$(awk "/^clean:/{f=1;next} f&&/^\t/{n++} f&&!/^\t/{exit} END{print n}" makefile)" = 2 ]'
check rm_def 'grep -qx "RM := rm -rf" makefile'
touch eRTPS
check clean_removes_everything 'make clean "C++_DEPS=" CPP_DEPS= C_UPPER_DEPS= >/dev/null 2>&1; [ ! -e a.o ] && [ ! -e b.o ] && [ ! -e eRTPS ]'
finish
