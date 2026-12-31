#!/usr/bin/env bash
# Unit u0b0549cb82 — ReleaseBuildMakefile.lean sentences (58 theorems: Release/makefile semantics).
# Covers every theorem in MODULE release_build_makefile from .einsteinOS/theory.md.
# The Release makefile has the same structure as the Debug one (both "eRTPS", same dep vars,
# same source includes); this script validates it at the Release/makefile path.
set -u
CONFIG="${1:-Release}"
REPO="$(cd "$(dirname "$0")/.." && pwd)"
MK="$REPO/$CONFIG/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
fail=0
check() { if eval "$2"; then :; else echo "FAIL $1"; fail=$((fail+1)); fi; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fresh() { rm -rf "$T/w"; mkdir -p "$T/w/$CONFIG"; cp "$MK" "$T/w/$CONFIG/makefile"; cd "$T/w/$CONFIG"; }
SRCS="sources.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk
utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk
utils/pcTests/MessageCreatorTest/subdir.mk
src/cpp/subdir.mk
output/eprosimartps/release/subdir.mk
output/eprosimartps/debug/subdir.mk
subdir.mk
objects.mk"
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

# § generated: "Automatically-generated file. Do not edit!"
fresh; check generated 'grep -q "Automatically-generated file. Do not edit!" makefile'

# § rm_def: RM := rm -rf
check rm_def 'grep -qx "RM := rm -rf" makefile'

# § includes_optional: all includes are -include (optional), never bare include.
check includes_optional '! grep -qE "^include " makefile'

stubs; ORD=$(order)

# § init_first: ../makefile.init is included first.
check init_first '[[ "$ORD" == "../makefile.init "* ]]'

# § sources_bracketed: source lists begin with sources.mk and end with objects.mk.
check sources_bracketed '[[ "$ORD" == *"sources.mk "* ]] && [[ "$ORD" == *"objects.mk "* ]]'

# § source_count: exactly nine source-list files are included.
check source_count '[ "$(grep -c "^-include .*\.mk$" makefile)" = 9 ]'

# § defs_position: ../makefile.defs comes after deps and before ../makefile.targets.
check defs_position 'dn=$(grep -n "include ../makefile.defs" makefile|cut -d: -f1|head -1); tn=$(grep -n "include ../makefile.targets" makefile|cut -d: -f1|head -1); [ -n "$dn" ]&&[ -n "$tn" ]&&[ "$dn" -lt "$tn" ]'

# § targets_last: ../makefile.targets is included last.
check targets_last '[[ "$ORD" == *" ../makefile.targets " ]]'

CORD=$(order clean)

# § clean_no_deps: no dependency file is included when the goal is clean.
check clean_no_deps '! [[ "$CORD" == *".d "* ]]'

# § deps_included: non-empty dependency variables are included, in order.
check deps_included '[ "$(echo "$ORD"|tr " " "\n"|grep "\.d$"|tr "\n" " ")" = "p.d a.d z.d " ]'

# § empty_var_skipped: empty dependency variables are not included.
check empty_var_skipped '! [[ "$ORD" == *"C_DEPS"* ]]&&! [[ "$ORD" == *"CC_DEPS"* ]]'

LINK=$(recipe eRTPS); ALL=$(recipe all)

# § all_deps: all depends on eRTPS.
check all_deps 'make -p -n all 2>/dev/null|grep -qx "all: eRTPS"'

# § all_is_link: recipe for all equals recipe for eRTPS.
check all_is_link '[ -n "$ALL" ]&&[ "$ALL" = "$LINK" ]'

# § target_deps: eRTPS depends on $(OBJS) $(USER_OBJS).
check target_deps 'make -p -n eRTPS 2>/dev/null|grep -qx "eRTPS: a.o b.o u.o"'

# § link_command: g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS).
check link_command 'grep -q "g++  -o \"eRTPS\"" <<<"$LINK"'

# § link_announced: echo before and after the link step.
check link_announced 'grep -q "Building target:" <<<"$LINK"&&grep -q "Finished building target:" <<<"$LINK"'

# § clean_removes: clean removes all build products.
fresh; cat > ../makefile.defs <<'X'
sp := $(empty) $(empty)
OBJS := a.o b.o$(sp)
EXECUTABLES := x.exe$(sp)
X
touch a.o b.o x.exe eRTPS keep.c
check clean_removes 'make -s clean >/dev/null 2>&1&&[ ! -e a.o ]&&[ ! -e b.o ]&&[ ! -e x.exe ]&&[ ! -e eRTPS ]&&[ -e keep.c ]'

fresh
# § phony_targets: .PHONY: all clean dependents
check phony_targets 'grep -qx ".PHONY: all clean dependents" makefile'

# § secondary_empty: .SECONDARY: has no prerequisites.
check secondary_empty 'grep -qx ".SECONDARY:" makefile'

# § other_goal_empty: no other goal has a recipe.
fresh; check other_goal_empty '! make -n somethingelse >/dev/null 2>&1'

# Statement-level checks (sentence_statement_* theorems)
fresh; stubs; ORD=$(order); LINK=$(recipe eRTPS)
check stmt_include_init '[[ "$ORD" == "../makefile.init "* ]]'
check stmt_rm 'grep -qx "RM := rm -rf" makefile'
check stmt_sources '[ "$(grep -c "^-include .*\.mk$" makefile)" = 9 ]'
check stmt_ifneq_clean 'grep -q "ifneq (\$(MAKECMDGOALS),clean)" makefile'
check stmt_six_blocks '[ "$(grep -c "^ifneq (\$(strip \$(.*_DEPS)),)$" makefile)" = 6 ]'
check stmt_defs 'grep -qE "^-include \.\./makefile\.defs$" makefile'
check stmt_all '[ "$(recipe all)" = "$LINK" ]'
check stmt_target 'grep -qx "eRTPS: \$(OBJS) \$(USER_OBJS)" makefile'
check stmt_echo_before 'grep -q "Building target" <<<"$LINK"&&grep -q "Invoking: Cross G++ Linker" <<<"$LINK"'
check stmt_link 'grep -q "g++  -o \"eRTPS\" a.o b.o u.o -lm" <<<"$LINK"'
check stmt_echo_after 'grep -q "Finished building target" <<<"$LINK"'
check stmt_clean 'make -n clean 2>/dev/null|grep -v "^INC"|grep -q "rm -rf .* eRTPS"'
check stmt_phony 'grep -qx ".PHONY: all clean dependents" makefile'
check stmt_secondary 'grep -qx ".SECONDARY:" makefile'
check stmt_targets 'grep -qE "^-include \.\./makefile\.targets$" makefile'
fresh; check stmt_optional 'make -n all >/dev/null 2>&1'
fresh; stubs; check stmt_no_other '[ "$(grep -cE "^[A-Za-z][A-Za-z0-9_.]*:([^=]|$)" makefile)" = 3 ]'

# Field-level checks (Makefile structure fields)
fresh
check field_rm 'grep -qx "RM := rm -rf" makefile'
check field_pre_includes 'head -20 makefile|grep -q "../makefile.init"'
for sf in sources.mk objects.mk "src/cpp/subdir.mk"; do
  check "field_source" 'grep -q "'"$sf"'" makefile'
done
check field_post_includes 'grep -q "../makefile.defs" makefile'
check field_last_includes 'tail -5 makefile|grep -q "../makefile.targets"'
for dv in 'C++_DEPS' 'C_DEPS' 'CC_DEPS' 'CPP_DEPS' 'CXX_DEPS' 'C_UPPER_DEPS'; do
  check "field_depvar" 'grep -q "'"$dv"'" makefile'
done
check field_phony 'grep -q "all clean dependents" makefile'
check field_secondary 'grep -qx ".SECONDARY:" makefile'
check field_all_deps 'grep -q "all: eRTPS" makefile'
check field_target 'grep -q "eRTPS:" makefile'
check field_link_recipe 'grep -q "g++  -o \"eRTPS\"" makefile'
# clean recipe line starts with a real TAB (BRE has no \t escape), then -$(RM)
check field_clean_recipe 'grep -q "^$(printf "\t")-\$(RM)" makefile'

[ $fail = 0 ] && echo "$CONFIG makefile sentences (u0b0549cb82): all passed" || echo "$fail failure(s)"
exit $fail
