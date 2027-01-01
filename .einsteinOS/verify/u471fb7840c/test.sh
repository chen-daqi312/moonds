#!/usr/bin/env bash
# Unit u471fb7840c (RtpsMessageTypes, CdrMessageCodec, CdrMessageCreator, CdrMessageCreatorImpl): this unit's per-definition tests, then every registered test.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
cd "${ROOT}/build/u471fb7840c"
ctest --output-on-failure --no-tests=error -R '^test_u471fb7840c_'
ctest --output-on-failure
