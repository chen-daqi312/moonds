#!/usr/bin/env bash
# Unit uad49ca4660: 6 theory-module sentence checks (GapSubmessage, HeartbeatSubmessage,
# ReleaseBuildMakefile, RtpsHeaderEncoding, RtpsMessageCreatorContract, RtpsMessageReceiver),
# the port map, then the full ctest suite.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$REPO/build/uad49ca4660"
./test_uad49ca4660_gap_sentences
./test_uad49ca4660_heartbeat_sentences
bash "$REPO/tests/test_uad49ca4660_release_makefile.sh"
./test_uad49ca4660_header_encoding_sentences
./test_uad49ca4660_creator_contract_sentences
./test_uad49ca4660_receiver_sentences
# every port line names a definition that exists in the file it names
while IFS=$'\t' read -r _ _ file name; do
  short="${name##*::}"
  grep -q "$short" "$REPO/$file" || { echo "port: $name not in $file"; exit 1; }
done < "$REPO/.einsteinOS/port/uad49ca4660.tsv"
[ "$(wc -l < "$REPO/.einsteinOS/port/uad49ca4660.tsv")" -eq 5 ]
ctest --output-on-failure
