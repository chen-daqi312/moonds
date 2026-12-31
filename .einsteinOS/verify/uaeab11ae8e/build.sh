#!/usr/bin/env bash
# Unit uaeab11ae8e (StatelessWriterReaderLocators, ReaderLocator): build moonds (library + all tests,
# including tests/uaeab11ae8e/*) with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/uaeab11ae8e && cd build/uaeab11ae8e
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
