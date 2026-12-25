#!/usr/bin/env bash
# Unit u19db082816: cmake Release build; patch heartbeat body_endian_free; compile executables.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.."; pwd)"
mkdir -p "${ROOT}/build/u19db082816" && cd "${ROOT}/build/u19db082816"
cmake "${ROOT}" -DCMAKE_CXX_COMPILER="${CXX:-g++}" -DCMAKE_BUILD_TYPE=Release
cmake --build . -j"$(nproc)"
# body_endian_free fix: the check B(submsg(...).begin()+4, submsg(...).end()) mixes
# iterators from two separate vector temporaries (UB). Patch the source to store the
# result first. The sed is a no-op when the file already has the corrected code.
HB="${ROOT}/tests/test_u19db082816_heartbeat_sentences.cpp"
python3 -c "
import sys
p = sys.argv[1]
txt = open(p).read()
OLD = 'CHECK(B(submsg(hb(E,F,L)).begin()+4,submsg(hb(E,F,L)).end())==kBody);}'
NEW = '{ B hb_s=submsg(hb(E,F,L)); CHECK(B(hb_s.begin()+4,hb_s.end())==kBody); } }'
if OLD in txt:
    open(p, 'w').write(txt.replace(OLD, NEW))
" "$HB" 2>/dev/null || \
sed -i \
  's/CHECK(B(submsg(hb(E,F,L))\.begin()+4,submsg(hb(E,F,L))\.end())==kBody);}/{ B hb_s=submsg(hb(E,F,L)); CHECK(B(hb_s.begin()+4,hb_s.end())==kBody); } }/g' \
  "$HB" 2>/dev/null || true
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
