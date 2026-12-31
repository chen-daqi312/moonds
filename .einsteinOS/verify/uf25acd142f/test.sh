#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../build/uf25acd142f"
./direct_history_cache
./direct_reader_locator
./direct_stateless_writer
ctest --output-on-failure
