#!/usr/bin/env bash
# Unit u84ba2789bf — DebugBuildMakefile and ReleaseBuildMakefile: the shared per-sentence checks for both
# configurations, plus empty_var_skipped (a whitespace-only dependency variable is stripped and skipped)
# and clean_removes executed for real (products removed, missing files ignored).
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
for CONFIG in Debug Release; do
  bash "$ROOT/tests/test_debug_makefile.sh" "$CONFIG" || fail=$((fail+1))
  T=$(mktemp -d); mkdir -p "$T/$CONFIG"; cp "$ROOT/$CONFIG/makefile" "$T/$CONFIG/makefile"
  ( cd "$T/$CONFIG"
    # generated lists end with a space (as subdir.mk's "+=" lines do); C_DEPS holds whitespace only
    printf 'e :=\nOBJS := a.o $(e)\nCPP_DEPS := a.d $(e)\nC_DEPS := $(e)   $(e)\nCXX_DEPS := x.d $(e)\n' > objects.mk
    echo '$(info INC a.d)' > a.d; echo '$(info INC x.d)' > x.d
    order=$(make -n all 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' ')
    # non-empty dep vars included in declaration order (CPP_DEPS before CXX_DEPS), blank C_DEPS skipped
    [[ "$order" == "a.d x.d " ]] || { echo "FAIL $CONFIG empty_var_skipped: '$order'"; exit 1; }
    touch a.o eRTPS
    make clean >/dev/null 2>&1 || { echo "FAIL $CONFIG clean exit"; exit 1; }   # x.d etc. removed or absent: no error
    [ ! -e a.o ] && [ ! -e eRTPS ] && [ ! -e a.d ] || { echo "FAIL $CONFIG clean_removes"; exit 1; }
    make clean >/dev/null 2>&1 || { echo "FAIL $CONFIG clean on empty tree"; exit 1; }
  ) || fail=$((fail+1))
  rm -rf "$T"
done
[ $fail = 0 ] && echo "u84ba2789bf makefiles: all passed" || echo "$fail failure(s)"
exit $fail
