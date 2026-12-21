#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
# run the binary directly so ctest writes nothing into the tree
./build/message_receiver_test

