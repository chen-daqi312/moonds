#!/usr/bin/env bash
# ReleaseBuildMakefileStandalone: the g++ link line is in the eRTPS recipe, and the Release recipes
# (eRTPS, all, clean, other) are identical to Debug's.
set -u
R="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
check() { if eval "$2"; then :; else echo "FAIL: $1"; fail=$((fail+1)); fi; }
link='	g++  -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)'
check link_command 'grep -qxF "$link" "$R/Release/makefile"'
recipes() { T=$(mktemp -d); mkdir -p "$T/c"; cp "$1" "$T/c/makefile"
  (cd "$T/c"; for g in eRTPS all clean nothing; do echo "== $g"; make -n OBJS=o.o USER_OBJS=u.o LIBS=-lx "$g" 2>&1 | sed 's/^make.*No rule.*/NORULE/'; done); rm -rf "$T"; }
check release_eq_debug '[ "$(recipes "$R/Release/makefile")" = "$(recipes "$R/Debug/makefile")" ]'
# Debug lists the extra MsgCreateReceive fragments (DebugMakefile theory); only the recipes must match.
[ $fail = 0 ] && echo "all passed" || echo "$fail failure(s)"
exit $fail
