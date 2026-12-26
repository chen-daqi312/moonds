#!/usr/bin/env bash
# Unit udd8b2335bf (AckNackSubmessage, GapSubmessage, HeartbeatSubmessage,
# RtpsHeaderEncoding, RtpsMessageTypes): cmake Release build, then direct
# g++ compilation of the five theory-sentence tests.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/udd8b2335bf" && cd "${ROOT}/build/udd8b2335bf"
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
for t in test_udd8b2335bf_types \
          test_udd8b2335bf_header_encoding \
          test_udd8b2335bf_acknack \
          test_udd8b2335bf_gap \
          test_udd8b2335bf_heartbeat; do
    "${CXX_CMD}" ${FLAGS} "${LIB[@]}" "${ROOT}/tests/${t}.cpp" -o "${t}"
done
