#!/usr/bin/env bash
# Unit p31b375833d: run the unit's tests (Endpoint/Participant/ThreadListen back-pointers,
# RTPSReader/RTPSWriter association, ThreadSend loopback delivery, Endianness_t), then the full suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/p31b375833d
ctest --output-on-failure -R '^test_p31b375833d_'
ctest --output-on-failure
