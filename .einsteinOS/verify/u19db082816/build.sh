#!/usr/bin/env bash
# Unit u19db082816: cmake Release build then compile sentence-test executables.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u19db082816" && cd "${ROOT}/build/u19db082816"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
CXX_CMD="${CXX:-g++}"
LIB=(
  "${ROOT}/src/rtps/CDRMessage.cpp"
  "${ROOT}/src/rtps/CDRMessageCreator.cpp"
  "${ROOT}/src/rtps/AckNackMsg.cpp"
  "${ROOT}/src/rtps/GapMsg.cpp"
  "${ROOT}/src/rtps/HeartbeatMsg.cpp"
  "${ROOT}/src/rtps/DataMsg.cpp"
  "${ROOT}/src/rtps/MessageReceiver.cpp"
)
FLAGS="-std=c++14 -I${ROOT}/include"
for t in test_u19db082816_acknack_sentences \
          test_u19db082816_gap_sentences \
          test_u19db082816_heartbeat_sentences; do
    "${CXX_CMD}" ${FLAGS} "${LIB[@]}" "${ROOT}/tests/${t}.cpp" -o "${t}"
done
