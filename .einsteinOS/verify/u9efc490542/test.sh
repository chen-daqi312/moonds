#!/usr/bin/env bash
# Unit u9efc490542: the port map names only defined names, this unit's sentence checks
# (buffer, types, creator), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
while IFS=$'\t' read -r rf rn f n; do
  s="${n##*::}"
  if [[ "$n" == *::* ]]; then grep -qF "$n(" "$f"
  else grep -Eq "(#define $s\b|struct $s\b|class $s\b|constexpr [A-Za-z_]+ $s\b)" "$f"; fi \
    || { echo "port: $n is not defined in $f (for $rf $rn)"; exit 1; }
done < .einsteinOS/port/u9efc490542.tsv
echo "port: $(wc -l < .einsteinOS/port/u9efc490542.tsv) definitions mapped"
cd build/u9efc490542
./test_u9efc490542_buffer_sentences
./test_u9efc490542_types_sentences
./test_u9efc490542_creator_sentences
ctest --output-on-failure
