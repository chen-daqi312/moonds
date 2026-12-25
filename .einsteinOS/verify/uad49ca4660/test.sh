#!/usr/bin/env bash
# Unit uad49ca4660: 6 theory-module sentence checks (GapSubmessage, HeartbeatSubmessage,
# ReleaseBuildMakefile, RtpsHeaderEncoding, RtpsMessageCreatorContract, RtpsMessageReceiver),
# then the full ctest suite.
set -euo pipefail
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$REPO/build/uad49ca4660"
./test_uad49ca4660_gap_sentences
./test_uad49ca4660_heartbeat_sentences
bash "$REPO/tests/test_uad49ca4660_release_makefile.sh"
./test_uad49ca4660_header_encoding_sentences
./test_uad49ca4660_creator_contract_sentences
./test_uad49ca4660_receiver_sentences
ctest --output-on-failure
