#!/usr/bin/env bash
# Unit p3825877c06: runs the port test (one behaviour check per ported definition:
# Endpoint, Participant, RTPSWriter, WriterParams, the version macros, Endianness_t)
# and the whole ctest suite.
set -euo pipefail
cd "$(dirname "$0")/../../../build/p3825877c06"
./direct_port
ctest --output-on-failure
