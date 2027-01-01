#!/usr/bin/env bash
# Unit u602c2a444a (HistoryCache, ReaderLocator, StatelessWriter, Participant, DomainParticipant,
# ThreadListen): build moonds (library + all tests, including test_u602c2a444a_definitions) with gcc+cmake.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p build/u602c2a444a && cd build/u602c2a444a
cmake ../.. -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
