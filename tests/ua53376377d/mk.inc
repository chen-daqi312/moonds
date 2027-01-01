# Shared helpers for the ParticipantTestBuild sentence tests (ua53376377d). Usage: . mk.inc
set -eu  # no pipefail: `grep -m1` may close a pipe early on purpose
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SRC="$REPO/utils/pcTests/ParticipantTest"
fail=0
check() { if eval "$2"; then :; else echo "FAIL $1"; fail=$((fail+1)); fi; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
# A private copy of the test directory, so builds never touch the source tree.
cp "$SRC/Makefile" "$SRC/ParticipantTest.cpp" "$SRC/ParticipantTest.hpp" "$T/"
cd "$T"
M() { make --no-print-directory MOONDS_DIR="$REPO" TARGET=tgt "$@"; }
# Value of a make variable as the Makefile computes it.
var() { local n="$1"; shift; M -s --eval 'print-%: ; @printf "%s\n" "$($*)"' "$@" "print-$n"; }
finish() { [ "$fail" = 0 ] && echo "all passed" || echo "$fail failure(s)"; exit "$fail"; }
