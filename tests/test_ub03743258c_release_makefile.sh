#!/usr/bin/env bash
# Unit ub03743258c: one check per theory sentence of ReleaseBuildMakefile.
# 1. Release/makefile is run with GNU make by the stub-tree checker (tests/test_ucf599c74c6_debug_makefile.sh
#    Release); every theorem a Release sentence names must come back "ok" from that run.
# 2. The Release configuration is then used for real: its link recipe builds an executable eRTPS from
#    moonds' own RTPS sources, and its clean recipe removes it.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
MK="$ROOT/Release/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
fail=0
check() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; fail=$((fail+1)); fi; }

OUT=$(bash "$ROOT/tests/test_ucf599c74c6_debug_makefile.sh" Release 2>&1)
okf() { grep -qx "ok   $1" <<<"$OUT"; }
alls() { local t; for t in "$@"; do okf "$t" || return 1; done; }

# --- Summary ---
# The Release configuration's generated makefile includes the generated source lists in order.  → init_first, sources_bracketed, targets_last
check summary_includes 'alls init_first sources_bracketed targets_last'
# It includes the compiler dependency files except when cleaning.  → clean_no_deps, deps_included
check summary_deps 'alls clean_no_deps deps_included'
# It links every object into the executable eRTPS with g++.  → link_command, all_is_link
check summary_link 'alls link_command all_is_link'
# It provides clean, which removes the build products.  → clean_removes
check summary_clean 'alls clean_removes'

# --- Source semantics ---
# The file is generated ("Do not edit").  → generated
check generated 'alls generated'
# RM is rm -rf.  → rm_def
check rm_def 'alls rm_def'
# ../makefile.init is included first.  → init_first
check init_first 'alls init_first'
# The source lists run from sources.mk to objects.mk, nine files in all.  → sources_bracketed, source_count
check sources 'alls sources_bracketed source_count'
# The dependency files come next, then ../makefile.defs.  → defs_position
check defs_position 'alls defs_position'
# ../makefile.targets is included last.  → targets_last
check targets_last 'alls targets_last'
# All includes are optional (-include): missing files are skipped.  → includes_optional
check includes_optional 'alls includes_optional'
# No dependency file is included when the goal is clean.  → clean_no_deps
check clean_no_deps 'alls clean_no_deps'
# Otherwise exactly the non-empty dependency variables are included, in order.  → deps_included, empty_var_skipped
check deps 'alls deps_included empty_var_skipped'
# all depends on eRTPS, and builds it with the same recipe.  → all_deps, all_is_link
check all 'alls all_deps all_is_link'
# eRTPS depends on $(OBJS) $(USER_OBJS).  → target_deps
check target_deps 'alls target_deps'
# eRTPS is linked by g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS).  → link_command
check link_command 'alls link_command'
# The link is announced before it runs and after it finishes.  → link_announced
check link_announced 'alls link_announced'
# clean removes every dependency list, the objects, the executables and eRTPS, ignoring errors.  → clean_removes
check clean_removes 'alls clean_removes'
# .PHONY: all clean dependents.  → phony_targets
check phony_targets 'alls phony_targets'
# .SECONDARY: has no prerequisites, so no intermediate file is deleted.  → secondary_empty
check secondary_empty 'alls secondary_empty'
# No other goal has a recipe.  → other_goal_empty
check other_goal_empty 'alls other_goal_empty'

# --- Statement coverage: every line of Release/makefile ---
for s in stmt_include_init stmt_rm stmt_sources stmt_ifneq_clean stmt_six_blocks stmt_defs stmt_all stmt_target \
         stmt_echo_before stmt_link stmt_echo_after stmt_clean stmt_phony stmt_secondary stmt_targets stmt_optional stmt_no_other; do
  check "$s" "alls $s"
done

# --- The Release configuration used for real ---
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/Release"; cp "$MK" "$T/Release/makefile"; cd "$T/Release"
i=0; OBJS=""
for src in "$ROOT"/src/rtps/*.cpp; do
  g++ -std=c++14 -O2 -I"$ROOT/include" -c "$src" -o "o$i.o" || fail=$((fail+1)); OBJS="$OBJS o$i.o"; i=$((i+1))
done
cat > main.cpp <<'X'
#include "moonds/rtps/MessageReceiver.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessage_t m; SubmsgHeartbeat_t h; GuidPrefix_t gp;
    if (!CDRMessageCreator::createMessageHeartbeat(&m, gp, &h) || m.w_pos != 52) return 1;
    MessageReceiver r; octet a[16] = {}; r.processMsg(gp, a, m.buffer.data(), short(m.w_pos));
    return r.message().max_size == 52 ? 0 : 1;
}
X
g++ -std=c++14 -O2 -I"$ROOT/include" -c main.cpp -o main.o || fail=$((fail+1))
echo "OBJS := $OBJS" > objects.mk; echo "USER_OBJS := main.o" >> objects.mk
# all: the Release link recipe produces a working eRTPS from moonds' objects.  → all_is_link, link_command
check release_links 'make -s all >/dev/null 2>&1 && [ -x eRTPS ] && ./eRTPS'
# clean: the Release clean recipe removes the objects and eRTPS.  → clean_removes
check release_cleans 'make -s clean >/dev/null 2>&1 && [ ! -e eRTPS ] && [ ! -e o0.o ] && [ -e main.cpp ]'

[ $fail = 0 ] && echo "Release makefile sentences (ub03743258c): all passed" || { echo "$OUT" | grep '^FAIL'; echo "$fail failure(s)"; }
exit $fail

