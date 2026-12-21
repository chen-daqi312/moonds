#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
# run the binaries directly so ctest writes nothing into the tree
./build/message_receiver_test
./build/cdr_message_creator_test
./build/data_submessage_test
./build/gap_heartbeat_submessage_test
./build/acknack_submessage_test
./build/pc_message_creator_test

