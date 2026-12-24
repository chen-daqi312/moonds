#!/usr/bin/env bash
set -euo pipefail
. "$(dirname "$0")/common.sh"
tree_sum(){(cd "$ROOT"&&find . -path ./.git -prune -o -type f -print0|LC_ALL=C sort -z|xargs -0 -r sha1sum|sha1sum|cut -d' ' -f1);}
BEFORE="$(tree_sum)"
bash "$(dirname "$0")/build.sh"
(cd "$OUT/build"&&ctest --output-on-failure)
for t in $UNIT_TESTS;do echo "== $t";"$OUT/build/u3fa_${t}_test";done
SFLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake_cfg "$OUT/build-asan" Debug "$SFLAGS"
unit_compile "$OUT/build-asan" "$SFLAGS"
for t in $UNIT_TESTS;do echo "== asan $t";"$OUT/build-asan/u3fa_${t}_test";done
AFTER="$(tree_sum)"
[ "$BEFORE" = "$AFTER" ] || { echo "smoke changed source tree" >&2;exit 3;}
echo "source tree unchanged ($AFTER)"
