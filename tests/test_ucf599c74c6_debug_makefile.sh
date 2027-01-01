#!/usr/bin/env bash
# Unit ucf599c74c6: one check per theory sentence of DebugBuildMakefile.
# Runs Debug/makefile with GNU make in a scratch tree whose include files are stubs that
# announce themselves, so include order, dependency handling and recipes are observed, not grepped.
set -u
CONFIG="${1:-Debug}"
MK="$(cd "$(dirname "$0")/.." && pwd)/$CONFIG/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
fail=0
check() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; fail=$((fail+1)); fi; }

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fresh() {  # a scratch tree with only the makefile
  rm -rf "$T/w"; mkdir -p "$T/w/$CONFIG"; cp "$MK" "$T/w/$CONFIG/makefile"; cd "$T/w/$CONFIG"
}
SRCS="sources.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk
utils/pcTests/MessageCreatorTest/subdir.mk
src/cpp/subdir.mk
output/eprosimartps/release/subdir.mk
output/eprosimartps/debug/subdir.mk
subdir.mk
objects.mk"
stubs() {  # every include announces itself; objects.mk defines the build variables
  for f in ../makefile.init $SRCS ../makefile.defs ../makefile.targets; do
    mkdir -p "$(dirname "$f")"; echo "\$(info INC $f)" > "$f"
  done
  cat >> objects.mk <<'X'
OBJS := a.o b.o
USER_OBJS := u.o
LIBS := -lm
C++_DEPS := p.d
C_DEPS :=   
CC_DEPS :=
CPP_DEPS := a.d
CXX_DEPS :=
C_UPPER_DEPS := z.d
X
  for d in p.d a.d z.d; do echo "\$(info INC $d)" > $d; done
  touch a.o b.o u.o
}
order() { make -n "${1:-all}" 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' '; }
recipe() { make -n "$1" 2>/dev/null | grep -v '^INC'; }

# --- Source semantics ---
fresh
# The file is generated ("Do not edit").  → generated
check generated 'grep -q "Automatically-generated file. Do not edit!" makefile'
# RM is rm -rf.  → rm_def
check rm_def '[ "$(make -s --eval="show-rm:;@echo \$(RM)" show-rm 2>/dev/null)" = "rm -rf" ]'
# All includes are optional (-include): missing files are skipped.  → includes_optional
check includes_optional 'make -n all >/dev/null 2>&1 && ! grep -qE "^include " makefile'
stubs
ORD=$(order)
# ../makefile.init is included first.  → init_first
check init_first '[[ "$ORD" == "../makefile.init "* ]]'
# The source lists run from sources.mk to objects.mk, nine files in all.  → sources_bracketed, source_count
want=$(echo "$SRCS" | tr '\n' ' ')
check sources_bracketed '[[ "$ORD" == "../makefile.init $want"* ]]'
check source_count '[ "$(echo "$ORD" | tr " " "\n" | grep -c "\.mk$")" = 9 ]'
# The dependency files come next, then ../makefile.defs.  → defs_position
check defs_position '[[ "$ORD" == *"objects.mk p.d a.d z.d ../makefile.defs "* ]]'
# ../makefile.targets is included last.  → targets_last
check targets_last '[[ "$ORD" == *" ../makefile.targets " ]]'
# No dependency file is included when the goal is clean.  → clean_no_deps
CORD=$(order clean)
check clean_no_deps '! [[ "$CORD" == *".d "* ]] && [[ "$CORD" == *"../makefile.defs ../makefile.targets "* ]]'
# Otherwise exactly the non-empty dependency variables are included, in order.  → deps_included, empty_var_skipped
check deps_included '[ "$(echo "$ORD" | tr " " "\n" | grep "\.d$" | tr "\n" " ")" = "p.d a.d z.d " ]'
check empty_var_skipped '[ "$(grep -c "^ifneq (\$(strip \$(.*_DEPS)),)$" makefile)" = 6 ] && make -n all >/dev/null 2>&1'
LINK=$(recipe eRTPS); ALL=$(recipe all)
# all depends on eRTPS, and builds it with the same recipe.  → all_deps, all_is_link
check all_deps 'make -p -n all 2>/dev/null | grep -qx "all: eRTPS"'
check all_is_link '[ -n "$ALL" ] && [ "$ALL" = "$LINK" ]'
# eRTPS depends on $(OBJS) $(USER_OBJS).  → target_deps
touch -d "2020-01-01" a.o b.o u.o; touch -d "2021-01-01" eRTPS
check target_deps 'make -q eRTPS >/dev/null 2>&1; up=$?; touch -d "2022-01-01" u.o; make -q eRTPS >/dev/null 2>&1; stale=$?; [ $up = 0 ] && [ $stale = 1 ]'
rm -f eRTPS
# eRTPS is linked by g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS).  → link_command
check link_command 'grep -qx "g++  -o \"eRTPS\" a.o b.o u.o -lm" <<<"$LINK"'
# The link is announced before it runs and after it finishes.  → link_announced
check link_announced '[ "$(grep -n -e "Building target: eRTPS" -e "Invoking: Cross G++ Linker" -e "^g++ " -e "Finished building target: eRTPS" <<<"$LINK" | cut -d: -f1 | tr "\n" " ")" = "1 2 3 4 " ]'
# clean removes every dependency list, the objects, the executables and eRTPS, ignoring errors.  → clean_removes
fresh; cat > ../makefile.defs <<'X'
# as the generated subdir.mk lists are written: each list ends in a space
sp := $(empty) $(empty)
OBJS := a.o b.o$(sp)
EXECUTABLES := x.exe$(sp)
X
touch a.o b.o x.exe eRTPS keep.c
check clean_removes 'make -s clean >/dev/null 2>&1 && [ ! -e a.o ] && [ ! -e b.o ] && [ ! -e x.exe ] && [ ! -e eRTPS ] && [ -e keep.c ] && make -s clean RM=false >/dev/null 2>&1'
# .PHONY: all clean dependents.  → phony_targets
fresh; touch all clean dependents
check phony_targets 'make -n all 2>/dev/null | grep -q "^g++ " && make -n clean 2>/dev/null | grep -q "rm -rf" && make -p -n all 2>/dev/null | grep -qx ".PHONY: all clean dependents"'
# .SECONDARY: has no prerequisites, so no intermediate file is deleted.  → secondary_empty
fresh; cat > ../makefile.targets <<'X'
%.mid: ; @echo m > $@
%.o: %.mid ; @cp $< $@
OBJS := k.o
X
check secondary_empty 'grep -qx ".SECONDARY:" makefile && make -s k.o >/dev/null 2>&1 && [ -e k.mid ]'
# No other goal has a recipe.  → other_goal_empty
fresh
check other_goal_empty '! make -n somethingelse >/dev/null 2>&1 && ! make -s -n dependents 2>/dev/null | grep -q .'

# --- Statement coverage (each line of Debug/makefile → the check that runs it) ---
fresh; stubs; ORD=$(order); LINK=$(recipe eRTPS)
# -include ../makefile.init  → init_first
check stmt_include_init '[[ "$ORD" == "../makefile.init "* ]]'
# RM := rm -rf  → rm_def
check stmt_rm 'grep -qx "RM := rm -rf" makefile'
# -include sources.mk … objects.mk (nine lines)  → sources_bracketed, source_count
check stmt_sources '[ "$(grep -c "^-include .*\.mk$" makefile)" = "$([ "$CONFIG" = Debug ] && echo 12 || echo 9)" ]'
# ifneq ($(MAKECMDGOALS),clean)  → clean_no_deps
check stmt_ifneq_clean '[[ "$(order clean)" != *"a.d"* ]] && [[ "$ORD" == *"a.d"* ]]'
# ifneq ($(strip $(X_DEPS)),) (six blocks)  → deps_included, empty_var_skipped
check stmt_six_blocks '[ "$(grep -c "^-include \$(.*_DEPS)$" makefile)" = 6 ]'
# -include ../makefile.defs  → defs_position
check stmt_defs '[[ "$ORD" == *"z.d ../makefile.defs"* ]]'
# all: eRTPS  → all_deps, all_is_link
check stmt_all '[ "$(recipe all)" = "$LINK" ]'
# eRTPS: $(OBJS) $(USER_OBJS)  → target_deps
check stmt_target 'make -p -n eRTPS 2>/dev/null | grep -qx "eRTPS: a.o b.o u.o"'
# @echo Building target / Invoking: Cross G++ Linker  → link_announced
check stmt_echo_before '[ "$(sed -n 1,2p <<<"$LINK" | tr "\n" "|")" = "echo '"'"'Building target: eRTPS'"'"'|echo '"'"'Invoking: Cross G++ Linker'"'"'|" ]'
# g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)  → link_command
check stmt_link '[ "$(sed -n 3p <<<"$LINK")" = "g++  -o \"eRTPS\" a.o b.o u.o -lm" ]'
# @echo Finished building target  → link_announced
check stmt_echo_after '[ "$(sed -n 4p <<<"$LINK")" = "echo '"'"'Finished building target: eRTPS'"'"'" ]'
# clean: -$(RM) … eRTPS  → clean_removes
check stmt_clean 'make -n clean 2>/dev/null | grep -v "^INC" | grep -q "^rm -rf .* eRTPS$"'
# .PHONY: all clean dependents  → phony_targets
check stmt_phony 'grep -qx ".PHONY: all clean dependents" makefile'
# .SECONDARY:  → secondary_empty
check stmt_secondary 'make -p -n all 2>/dev/null | grep -qx ".SECONDARY:"'
# -include ../makefile.targets  → targets_last
check stmt_targets '[[ "$ORD" == *"../makefile.targets " ]]'
# every -include tolerates a missing file  → includes_optional
fresh
check stmt_optional 'make -n all >/dev/null 2>&1'
# no other target  → other_goal_empty
check stmt_no_other '[ "$(grep -cE "^[A-Za-z][A-Za-z0-9_.]*:([^=]|$)" makefile)" = 3 ]'   # all, eRTPS, clean

[ $fail = 0 ] && echo "$CONFIG makefile sentences: all passed" || echo "$fail failure(s)"
exit $fail

