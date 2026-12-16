#!/usr/bin/env bash
# Smoke test for unit u01293a4fba: every ctest test (the five adk_*_test plus
# the earlier units' tests), in Release and then under ASan + UBSan. Each test
# exits non-zero on any failed CHECK. Also checks every line of the port TSV
# names a definition in the file it names.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
BUILD="$ROOT/build"

TSV="$ROOT/.einsteinOS/port/u01293a4fba.tsv"
[ "$(wc -l < "$TSV")" -eq 30 ]
while IFS=$'\t' read -r _rf _rn f n; do
  case "$n" in
    *::*) pat="$n\(" ;;
    *) pat="(class|struct|using|enum class) $n\b|const [A-Za-z]+ $n =|std::string $n\(|std::shared_ptr<Event> $n\(" ;;
  esac
  grep -Eq "$pat" "$ROOT/$f" || { echo "port: $n not defined in $f" >&2; exit 1; }
done < "$TSV"

bash "$(dirname "$0")/build.sh"
(cd "$BUILD" && ctest --output-on-failure)

ASAN="$ROOT/build-asan"
if [ -f "$ASAN/CMakeCache.txt" ]; then
  home="$(sed -n 's/^CMAKE_HOME_DIRECTORY:INTERNAL=//p' "$ASAN/CMakeCache.txt")"
  if [ "$home" != "$ROOT" ]; then rm -rf "$ASAN"; fi
fi
if ! command -v g++ >/dev/null 2>&1 && [ -x /usr/local/corex/bin/clang++ ]; then
  export CXX=/usr/local/corex/bin/clang++
fi
cmake -S "$ROOT" -B "$ASAN" -DCMAKE_BUILD_TYPE=Debug -DBUILD_TESTING=ON \
  -DCMAKE_CXX_FLAGS="-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined"
cmake --build "$ASAN" -j"$(nproc)"
(cd "$ASAN" && ctest --output-on-failure)
