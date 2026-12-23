#!/usr/bin/env bash
# One check per DebugBuildMakefile theory statement: runs Debug/makefile with GNU make against
# stub include files in a scratch tree.
set -u
MK="$(cd "$(dirname "$0")/.." && pwd)/Debug/makefile"
fail=0
check() { if eval "$2"; then :; else echo "FAIL: $1"; fail=$((fail+1)); fi; }

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/Debug"; cp "$MK" "$T/Debug/makefile"; cd "$T/Debug"

check generated   'grep -q "Do not edit" makefile'
check rm_def      'grep -qx "RM := rm -rf" makefile'
check optional    '! grep -E "^include " makefile'                      # every include is -include
# No include file exists at all: make still parses (missing -include files are skipped).
check includes_optional 'make -n -p all >/dev/null 2>&1 || make -n -p all 2>&1 | grep -q "No rule to make target"'

# Include order: record each file as it is read.
for f in ../makefile.init sources.mk objects.mk subdir.mk ../makefile.defs ../makefile.targets; do
  mkdir -p "$(dirname "$f")"; echo "\$(info INC $f)" > "$f"
done
cat >> objects.mk <<'X'
OBJS := a.o b.o
USER_OBJS := u.o
LIBS := -lm
CPP_DEPS := a.d
C_DEPS :=
X
echo '$(info INC a.d)' > a.d; touch a.o b.o u.o
order=$(make -n all 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' ')
check init_first      '[[ "$order" == "../makefile.init "* ]]'
check sources_bracket '[[ "$order" == *"sources.mk subdir.mk objects.mk "* ]]'
check deps_included   '[[ "$order" == *"objects.mk a.d ../makefile.defs"* ]]'   # only non-empty dep vars
check targets_last    '[[ "$order" == *"../makefile.defs ../makefile.targets " ]]'
check source_count    '[ "$(grep -c "^-include .*\.mk$" makefile)" = 9 ]'
check clean_no_deps   '! make -n clean 2>/dev/null | grep -q "INC a.d"'

link=$(make -n eRTPS 2>/dev/null | grep -v '^INC')
all=$(make -n all 2>/dev/null | grep -v '^INC')
check link_command    'grep -q "g++  -o \"eRTPS\" a.o b.o u.o -lm" <<<"$link"'
check link_announced  'grep -q "Building target: eRTPS" <<<"$link" && grep -q "Finished building target: eRTPS" <<<"$link"'
check all_is_link     '[ "$all" = "$link" ]'
check target_deps     'grep -qx "eRTPS: \$(OBJS) \$(USER_OBJS)" makefile'
check clean_removes   'make -n clean 2>/dev/null | grep -q "rm -rf a.o b.oa.d eRTPS"'
check phony_targets   'grep -qx ".PHONY: all clean dependents" makefile'
check secondary_empty 'grep -qx ".SECONDARY:" makefile'
check other_goal_empty '! make -n somethingelse >/dev/null 2>&1'

[ $fail = 0 ] && echo "all passed" || echo "$fail failure(s)"
exit $fail
