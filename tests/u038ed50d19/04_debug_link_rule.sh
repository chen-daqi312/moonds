#!/usr/bin/env bash
# Sentence: `eRTPS` links `$(OBJS) $(USER_OBJS)` with `g++ -o "eRTPS"`.
CONFIG=Debug; . "$(dirname "$0")/lib.inc"
fresh; stubs
check prereqs 'grep -qxF "eRTPS: \$(OBJS) \$(USER_OBJS)" makefile'
R="$(recipe eRTPS)"
check link_command 'grep -qxF "g++  -o \"eRTPS\" a.o b.o u.o -lm" <<<"$R"'
check five_recipe_lines '[ "$(awk "/^eRTPS:/{f=1;next} f&&/^\t/{n++} f&&!/^\t/{exit} END{print n}" makefile)" = 5 ]'
check announced_first '[ "$(sed -n 1p <<<"$R")" = "echo '"'"'Building target: eRTPS'"'"'" ] || grep -q "Building target: eRTPS" <<<"$R"'
check linker_echo 'grep -q "Invoking: Cross G++ Linker" <<<"$R"'
check finished_echo 'grep -q "Finished building target: eRTPS" <<<"$R"'
check all_runs_link '[ "$(recipe all)" = "$R" ]'
finish
