#!/usr/bin/env bash
# Unit ub0f13bf4f2: the three theorem suites, then ctest.
set -euo pipefail
cd "$(dirname "$0")/../../.."
cd build/ub0f13bf4f2
./direct_test_ub0f13bf4f2_cdr_message
./direct_test_ub0f13bf4f2_cdr_message_creator
./direct_test_ub0f13bf4f2_data_serialization
ctest --output-on-failure
