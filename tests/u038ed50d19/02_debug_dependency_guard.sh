#!/usr/bin/env bash
# Sentence: each dependency variable (C++_DEPS, C_DEPS, CC_DEPS, CPP_DEPS, CXX_DEPS, C_UPPER_DEPS) is
# included only when the goal is not `clean` and the variable is non-empty.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
fresh; stubs
check all_includes_nonempty_only '[ "$(order all | tr " " "\n" | grep -E "\.d$" | tr "\n" " ")" = "p.d a.d z.d " ]'
check clean_includes_no_deps '! order clean | grep -qE "(p|a|z)\.d"'
check empty_vars_skipped '! order all | grep -q "CC_DEPS"'
for v in 'C++_DEPS' C_DEPS CC_DEPS CPP_DEPS CXX_DEPS C_UPPER_DEPS; do
  g1="ifneq (\$(strip \$($v)),)"; g2="-include \$($v)"
  check "guard_$v" 'grep -qxF -- "$g1" makefile && grep -qxF -- "$g2" makefile'
done
check six_guards '[ "$(grep -c "^ifneq (\$(strip" makefile)" = 6 ]'
check clean_guard 'grep -qxF "ifneq (\$(MAKECMDGOALS),clean)" makefile'
finish
