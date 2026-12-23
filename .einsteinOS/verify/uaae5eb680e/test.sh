#!/usr/bin/env bash
# Unit uaae5eb680e: run the CDR, ACKNACK, DATA, GAP, HEARTBEAT, MessageReceiver and Debug/Release makefile tests.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/uaae5eb680e && ctest --output-on-failure
