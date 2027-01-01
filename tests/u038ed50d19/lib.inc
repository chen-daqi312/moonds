# Shared helpers for the u038ed50d19 makefile-sentence tests. Usage: CONFIG=Debug|Release; . lib.inc
set -u
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
MK="$REPO/$CONFIG/makefile"
[ -f "$MK" ] || { echo "FAIL: $MK missing"; exit 1; }
fail=0
check() { if eval "$2"; then :; else echo "FAIL $1"; fail=$((fail+1)); fi; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# Fragment files in source order, taken from the makefile's own -include lines before the dep block.
FRAGS="$(sed -n '/^-include \.\.\/makefile\.init/,/^ifneq (\$(MAKECMDGOALS),clean)/p' "$MK" | sed -n 's/^-include //p' | grep -v '^\$')"
fresh() { rm -rf "$T/w"; mkdir -p "$T/w/$CONFIG"; cp "$MK" "$T/w/$CONFIG/makefile"; cd "$T/w/$CONFIG"; }
# Stub every included file with an $(info INC <name>) line; objects.mk defines the variables.
stubs() {
  for f in $FRAGS ../makefile.defs ../makefile.targets; do
    mkdir -p "$(dirname "$f")"; printf '$(info INC %s)\n' "$f" > "$f"
  done
  printf 'OBJS := a.o b.o\nUSER_OBJS := u.o\nLIBS := -lm\nC++_DEPS := p.d\nC_DEPS :=\nCC_DEPS :=\nCPP_DEPS := a.d\nCXX_DEPS :=\nC_UPPER_DEPS := z.d\n' >> objects.mk
  for d in p.d a.d z.d; do printf '$(info INC %s)\n' "$d" > "$d"; done
  touch a.o b.o u.o
}
order() { make -n "${1:-all}" 2>/dev/null | sed -n 's/^INC //p' | tr '\n' ' '; }
recipe() { make -n "$1" 2>/dev/null | grep -v '^INC'; }
finish() { [ "$fail" = 0 ] && echo "all passed" || echo "$fail failure(s)"; exit "$fail"; }
