#!/usr/bin/env bash
# Unit uad49ca4660 — ReleaseBuildMakefile.lean (58 theorems): Release/makefile, run through GNU make.
set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
MK="$REPO/Release/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
fail=0
check() { if eval "$2"; then :; else echo "FAIL $1"; fail=$((fail+1)); fi; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fresh() { rm -rf "$T/w"; mkdir -p "$T/w/Release"; cp "$MK" "$T/w/Release/makefile"; cd "$T/w/Release"; }
SRCS="sources.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk
utils/pcTests/MessageCreatorTest/subdir.mk
src/cpp/subdir.mk
output/eprosimartps/release/subdir.mk
output/eprosimartps/debug/subdir.mk
subdir.mk
objects.mk"
# Every includable file announces itself; objects.mk sets the build variables.
stubs() {
  for f in ../makefile.init $SRCS ../makefile.defs ../makefile.targets; do
    mkdir -p "$(dirname "$f")"; printf '$(info INC %s)\n' "$f" > "$f"
  done
  printf 'OBJS := a.o b.o\nUSER_OBJS := u.o\nLIBS := -lm\nC++_DEPS := p.d\nC_DEPS :=\nCC_DEPS :=\nCPP_DEPS := a.d\nCXX_DEPS :=\nC_UPPER_DEPS := z.d\n' >> objects.mk
  for d in p.d a.d z.d; do printf '$(info INC %s)\n' "$d" > $d; done
  touch a.o b.o u.o
}
order() { make -n "${1:-all}" 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' '; }
recipe() { make -n "$1" 2>/dev/null | grep -v '^INC'; }
WANT_SRCS="$(echo $SRCS) "

fresh
# generated / rm_def
check generated 'grep -q "Automatically-generated file. Do not edit!" makefile'
check rm_def 'grep -qx "RM := rm -rf" makefile && [ "$(make -p -n all 2>/dev/null | grep -x "RM := rm -rf" | head -1)" = "RM := rm -rf" ]'
# includes_optional: with no included file present at all, make still runs (every include is -include)
check includes_optional 'make -n all >/dev/null 2>&1 && ! grep -qE "^include " makefile'
stubs; ORD=$(order); CORD=$(order clean)
# init_first / targets_last / sources_bracketed / source_count / defs_position
check init_first '[[ "$ORD" == "../makefile.init "* ]]'
check targets_last '[[ "$ORD" == *" ../makefile.targets " ]]'
check sources_bracketed '[ "$(echo "$ORD" | cut -d" " -f2)" = "sources.mk" ] && [ "$(echo "$ORD" | cut -d" " -f10)" = "objects.mk" ]'
check source_count '[ "$(echo "$ORD" | cut -d" " -f2-10) " = "$WANT_SRCS" ]'
check defs_position '[ "$ORD" = "../makefile.init ${WANT_SRCS}p.d a.d z.d ../makefile.defs ../makefile.targets " ]'
# clean_no_deps / deps_included / empty_var_skipped
check clean_no_deps '[ "$CORD" = "../makefile.init ${WANT_SRCS}../makefile.defs ../makefile.targets " ]'
check deps_included '[ "$(echo "$ORD" | tr " " "\n" | grep "\.d$" | tr "\n" " ")" = "p.d a.d z.d " ]'
check empty_var_skipped '[ "$(echo "$ORD" | tr " " "\n" | grep -c "\.d$")" = 3 ]'
LINK=$(recipe eRTPS); ALL=$(recipe all)
# all_deps / target_deps / link_command / all_is_link / link_announced
check all_deps 'make -p -n all 2>/dev/null | grep -qx "all: eRTPS"'
check target_deps 'make -p -n eRTPS 2>/dev/null | grep -qx "eRTPS: a.o b.o u.o"'
check link_command 'grep -qx "g++  -o \"eRTPS\" a.o b.o u.o -lm" <<<"$LINK"'
check all_is_link '[ -n "$ALL" ] && [ "$ALL" = "$LINK" ]'
check link_announced '[ "$(head -1 <<<"$LINK")" = "echo '"'"'Building target: eRTPS'"'"'" ] && [ "$(sed -n 4p <<<"$LINK")" = "echo '"'"'Finished building target: eRTPS'"'"'" ]'
# clean_removes: dependency lists, objects, executables and eRTPS go; other files stay; errors ignored
fresh; cat > ../makefile.defs <<'X'
sp := $(empty) $(empty)
C++_DEPS := p.d$(sp)
OBJS := a.o b.o$(sp)
CPP_DEPS := c.d$(sp)
EXECUTABLES := x.exe$(sp)
X
touch p.d c.d a.o b.o x.exe eRTPS keep.c
check clean_removes 'make -s clean >/dev/null 2>&1 && [ ! -e p.d ] && [ ! -e c.d ] && [ ! -e a.o ] && [ ! -e b.o ] && [ ! -e x.exe ] && [ ! -e eRTPS ] && [ -e keep.c ]'
check clean_ignores_errors 'grep -q "^	-\$(RM) " makefile && make -s clean >/dev/null 2>&1'
# phony_targets: a file named all/clean does not stop the goal from running
fresh; stubs; touch all clean
check phony_targets 'grep -qx ".PHONY: all clean dependents" makefile && [ -n "$(recipe all)" ] && make -n clean 2>/dev/null | grep -q "rm -rf"'
# secondary_empty: .SECONDARY has no prerequisites
fresh; check secondary_empty 'grep -qx ".SECONDARY:" makefile && make -p -n all 2>/dev/null | grep -qx ".SECONDARY:"'
# other_goal_empty: any other goal has no rule here
fresh; stubs; check other_goal_empty '! make -n somethingelse >/dev/null 2>&1 && ! make -n dependents 2>/dev/null | grep -v "^INC" | grep -v "Nothing to be done" | grep -q .'

# The statement-coverage sentences, one per makefile statement.
fresh; stubs; ORD=$(order); LINK=$(recipe eRTPS)
check stmt_1_include_init 'grep -qx -- "-include ../makefile.init" makefile && [[ "$ORD" == "../makefile.init "* ]]'
check stmt_2_rm 'grep -qx "RM := rm -rf" makefile'
check stmt_3_sources '[ "$(grep -c "^-include .*\.mk$" makefile)" = 9 ]'
check stmt_4_ifneq_clean 'grep -qx "ifneq (\$(MAKECMDGOALS),clean)" makefile'
check stmt_5_six_blocks '[ "$(grep -c "^ifneq (\$(strip \$(.*_DEPS)),)$" makefile)" = 6 ]'
check stmt_6_defs 'grep -qx -- "-include ../makefile.defs" makefile'
check stmt_7_all 'grep -qx "all: eRTPS" makefile'
check stmt_8_target 'grep -qx "eRTPS: \$(OBJS) \$(USER_OBJS)" makefile'
check stmt_9_echo_before 'grep -q "Building target" <<<"$LINK" && grep -q "Invoking: Cross G++ Linker" <<<"$LINK"'
check stmt_10_link 'grep -qx "	g++  -o \"eRTPS\" \$(OBJS) \$(USER_OBJS) \$(LIBS)" makefile'
check stmt_11_echo_after 'grep -q "Finished building target" <<<"$LINK"'
check stmt_12_clean 'grep -qx "	-\$(RM) \$(C++_DEPS)\$(OBJS)\$(C_DEPS)\$(CC_DEPS)\$(CPP_DEPS)\$(EXECUTABLES)\$(CXX_DEPS)\$(C_UPPER_DEPS) eRTPS" makefile'
check stmt_13_phony 'grep -qx ".PHONY: all clean dependents" makefile'
check stmt_14_secondary 'grep -qx ".SECONDARY:" makefile'
check stmt_15_targets '[ "$(grep -v "^$" makefile | tail -1)" = "-include ../makefile.targets" ]'
fresh; check stmt_16_optional '! grep -qE "^include " makefile && make -n all >/dev/null 2>&1'
fresh
check stmt_17_no_other '[ "$(grep -cE "^[A-Za-z][A-Za-z0-9_.]*:([^=]|$)" makefile)" = 3 ]'
[ $fail = 0 ] && echo "Release makefile sentences: all passed" || echo "$fail failure(s)"
exit $fail
